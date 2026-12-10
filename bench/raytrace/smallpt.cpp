// smallpt, a path tracer by Kevin Beason, 2008 (MIT, LICENSE-smallpt.txt), parallelized with
// std::thread instead of OpenMP (github.com/antoyo, gist b2ec4e2f), the twin of raytrace.weir.
// One change: glibc's `erand48` is replaced by the same 48-bit LCG inlined, which raytrace.weir
// writes too, so neither side pays a library call per random number.
// Build: g++ -O3 -pthread smallpt.cpp -o smallpt; run: ./smallpt <samples per pixel>.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include <algorithm>
#include <atomic>
#include <thread>
#include <vector>

// POSIX drand48's step, X' = (a·X + c) mod 2^48, as a uniform double in [0, 1): erand48's value.
static inline double rand48(unsigned short state[3]) {
    uint64_t current = (uint64_t)state[0] | ((uint64_t)state[1] << 16) | ((uint64_t)state[2] << 32);
    uint64_t next = (current * 0x5DEECE66Dull + 0xB) & 0xFFFFFFFFFFFFull;
    state[0] = (unsigned short)next;
    state[1] = (unsigned short)(next >> 16);
    state[2] = (unsigned short)(next >> 32);
    return (double)next / 281474976710656.0;
}

struct Vec {
    double x, y, z; // Also used as an RGB color.

    Vec(double x = 0, double y = 0, double z = 0) : x(x), y(y), z(z) {}

    Vec operator+(const Vec &other) const { return Vec(x + other.x, y + other.y, z + other.z); }
    Vec operator-(const Vec &other) const { return Vec(x - other.x, y - other.y, z - other.z); }
    Vec operator*(double factor) const { return Vec(x * factor, y * factor, z * factor); }
    Vec mult(const Vec &other) const { return Vec(x * other.x, y * other.y, z * other.z); }
    Vec &norm() { return *this = *this * (1 / sqrt(x * x + y * y + z * z)); }
    double dot(const Vec &other) const { return x * other.x + y * other.y + z * other.z; }

    // Cross product.
    Vec operator%(const Vec &other) const {
        return Vec(y * other.z - z * other.y, z * other.x - x * other.z, x * other.y - y * other.x);
    }
};

struct Ray {
    Vec origin, direction;

    Ray(Vec origin, Vec direction) : origin(origin), direction(direction) {}
};

enum Reflection { DIFFUSE, SPECULAR, REFRACTIVE };

struct Sphere {
    double radius;
    Vec position, emission, color;
    Reflection reflection;

    Sphere(double radius, Vec position, Vec emission, Vec color, Reflection reflection)
        : radius(radius), position(position), emission(emission), color(color),
          reflection(reflection) {}

    // Returns the distance to the nearest hit in front of the ray, or 0 on a miss.
    double intersect(const Ray &ray) const {
        // Solves t^2*d.d + 2*t*(o-p).d + (o-p).(o-p) - R^2 = 0.
        Vec origin_to_center = position - ray.origin;
        double epsilon = 1e-4;
        double projection = origin_to_center.dot(ray.direction);
        double determinant =
            projection * projection - origin_to_center.dot(origin_to_center) + radius * radius;
        if (determinant < 0) {
            return 0;
        }
        determinant = sqrt(determinant);
        double distance = projection - determinant;
        if (distance > epsilon) {
            return distance;
        }
        distance = projection + determinant;
        return distance > epsilon ? distance : 0;
    }
};

// The walls are huge spheres, so their surfaces are nearly flat.
Sphere spheres[] = {
    Sphere(1e5, Vec(1e5 + 1, 40.8, 81.6), Vec(), Vec(.75, .25, .25), DIFFUSE),   // Left
    Sphere(1e5, Vec(-1e5 + 99, 40.8, 81.6), Vec(), Vec(.25, .25, .75), DIFFUSE), // Right
    Sphere(1e5, Vec(50, 40.8, 1e5), Vec(), Vec(.75, .75, .75), DIFFUSE),         // Back
    Sphere(1e5, Vec(50, 40.8, -1e5 + 170), Vec(), Vec(), DIFFUSE),               // Front
    Sphere(1e5, Vec(50, 1e5, 81.6), Vec(), Vec(.75, .75, .75), DIFFUSE),         // Bottom
    Sphere(1e5, Vec(50, -1e5 + 81.6, 81.6), Vec(), Vec(.75, .75, .75), DIFFUSE), // Top
    Sphere(16.5, Vec(27, 16.5, 47), Vec(), Vec(1, 1, 1) * .999, SPECULAR),       // Mirror
    Sphere(16.5, Vec(73, 16.5, 78), Vec(), Vec(1, 1, 1) * .999, REFRACTIVE),     // Glass
    Sphere(600, Vec(50, 681.6 - .27, 81.6), Vec(12, 12, 12), Vec(), DIFFUSE),    // Light
};
const int sphere_count = sizeof(spheres) / sizeof(Sphere);

inline double clamp(double value) { return value < 0 ? 0 : value > 1 ? 1 : value; }

// Gamma-corrects with gamma 2.2.
inline int to_int(double value) { return int(pow(clamp(value), 1 / 2.2) * 255 + .5); }

inline bool intersect(const Ray &ray, double &distance, int &id) {
    double infinity = distance = 1e20;
    for (int index = sphere_count; index--;) {
        double hit_distance = spheres[index].intersect(ray);
        if (hit_distance && hit_distance < distance) {
            distance = hit_distance;
            id = index;
        }
    }
    return distance < infinity;
}

Vec radiance(const Ray &ray, int depth, unsigned short *random_state) {
    double distance;
    int id = 0;
    if (!intersect(ray, distance, id)) {
        return Vec();
    }
    const Sphere &object = spheres[id];
    Vec hit = ray.origin + ray.direction * distance;
    Vec normal = (hit - object.position).norm();
    Vec oriented_normal = normal.dot(ray.direction) < 0 ? normal : normal * -1;
    Vec color = object.color;
    double max_reflectance = color.x > color.y && color.x > color.z ? color.x
                             : color.y > color.z                    ? color.y
                                                                    : color.z;
    if (++depth > 5) {
        // Russian roulette, which keeps the estimate unbiased.
        if (rand48(random_state) < max_reflectance) {
            color = color * (1 / max_reflectance);
        } else {
            return object.emission;
        }
    }

    if (object.reflection == DIFFUSE) {
        // Cosine-weighted sample of the hemisphere around the normal.
        double angle = 2 * M_PI * rand48(random_state);
        double radius_squared = rand48(random_state);
        double radius = sqrt(radius_squared);
        Vec w = oriented_normal;
        Vec u = ((fabs(w.x) > .1 ? Vec(0, 1) : Vec(1)) % w).norm();
        Vec v = w % u;
        Vec direction =
            (u * cos(angle) * radius + v * sin(angle) * radius + w * sqrt(1 - radius_squared))
                .norm();
        return object.emission + color.mult(radiance(Ray(hit, direction), depth, random_state));
    }

    Ray reflected(hit, ray.direction - normal * 2 * normal.dot(ray.direction));
    if (object.reflection == SPECULAR) {
        return object.emission + color.mult(radiance(reflected, depth, random_state));
    }

    bool entering = normal.dot(oriented_normal) > 0;
    double air_index = 1, glass_index = 1.5;
    double index_ratio = entering ? air_index / glass_index : glass_index / air_index;
    double direction_dot_normal = ray.direction.dot(oriented_normal);
    double cos_squared_transmitted =
        1 - index_ratio * index_ratio * (1 - direction_dot_normal * direction_dot_normal);
    if (cos_squared_transmitted < 0) {
        // Total internal reflection.
        return object.emission + color.mult(radiance(reflected, depth, random_state));
    }
    Vec transmitted = (ray.direction * index_ratio -
                       normal * ((entering ? 1 : -1) * (direction_dot_normal * index_ratio +
                                                        sqrt(cos_squared_transmitted))))
                          .norm();

    // Schlick's approximation of the Fresnel reflectance.
    double index_difference = glass_index - air_index, index_sum = glass_index + air_index;
    double normal_reflectance = index_difference * index_difference / (index_sum * index_sum);
    double cosine_term = 1 - (entering ? -direction_dot_normal : transmitted.dot(normal));
    double reflectance = normal_reflectance + (1 - normal_reflectance) * cosine_term * cosine_term *
                                                  cosine_term * cosine_term * cosine_term;
    double transmittance = 1 - reflectance;
    double reflect_probability = .25 + .5 * reflectance;
    double reflect_weight = reflectance / reflect_probability;
    double transmit_weight = transmittance / (1 - reflect_probability);

    // Past depth 2, follow one branch at random so the ray count stays linear in depth.
    return object.emission +
           color.mult(
               depth > 2
                   ? (rand48(random_state) < reflect_probability
                          ? radiance(reflected, depth, random_state) * reflect_weight
                          : radiance(Ray(hit, transmitted), depth, random_state) * transmit_weight)
                   : radiance(reflected, depth, random_state) * reflectance +
                         radiance(Ray(hit, transmitted), depth, random_state) * transmittance);
}

int main(int argc, char *argv[]) {
    int width = 1024, height = 768;
    // Each pixel has 2x2 subpixels, so the command-line sample count is split four ways.
    int samples = argc == 2 ? atoi(argv[1]) / 4 : 1;
    Ray camera(Vec(50, 52, 295.6), Vec(0, -0.042612, -1).norm());
    Vec camera_right = Vec(width * .5135 / height);
    Vec camera_up = (camera_right % camera.direction).norm() * .5135;
    std::vector<Vec> image(width * height);

    std::atomic<int> next_row{0};
    auto render_rows = [&] {
        for (int y; (y = next_row++) < height;) {
            fprintf(stderr, "\rRendering (%d spp) %5.2f%%", samples * 4, 100. * y / (height - 1));
            // Seeded from the row alone, so the image does not depend on thread scheduling.
            unsigned short random_state[3] = {0, 0, (unsigned short)(y * y * y)};
            for (int x = 0; x < width; x++) {
                int pixel_index = (height - y - 1) * width + x;
                for (int subpixel_y = 0; subpixel_y < 2; subpixel_y++) {
                    for (int subpixel_x = 0; subpixel_x < 2; subpixel_x++) {
                        Vec sum;
                        for (int sample = 0; sample < samples; sample++) {
                            // Tent filter offsets in [-1, 1].
                            double tent_x = 2 * rand48(random_state);
                            double offset_x = tent_x < 1 ? sqrt(tent_x) - 1 : 1 - sqrt(2 - tent_x);
                            double tent_y = 2 * rand48(random_state);
                            double offset_y = tent_y < 1 ? sqrt(tent_y) - 1 : 1 - sqrt(2 - tent_y);
                            Vec direction =
                                camera_right *
                                    (((subpixel_x + .5 + offset_x) / 2 + x) / width - .5) +
                                camera_up * (((subpixel_y + .5 + offset_y) / 2 + y) / height - .5) +
                                camera.direction;
                            // Rays start 140 units forward so they begin inside the room.
                            sum = sum +
                                  radiance(Ray(camera.origin + direction * 140, direction.norm()),
                                           0, random_state) *
                                      (1. / samples);
                        }
                        image[pixel_index] = image[pixel_index] +
                                             Vec(clamp(sum.x), clamp(sum.y), clamp(sum.z)) * .25;
                    }
                }
            }
        }
    };

    unsigned thread_count = std::max(1u, std::thread::hardware_concurrency());
    std::vector<std::thread> threads;
    for (unsigned thread_index = 0; thread_index < thread_count; thread_index++) {
        threads.emplace_back(render_rows);
    }
    for (std::thread &thread : threads) {
        thread.join();
    }

    FILE *file = fopen("image.ppm", "w");
    fprintf(file, "P3\n%d %d\n%d\n", width, height, 255);
    for (const Vec &pixel : image) {
        fprintf(file, "%d %d %d ", to_int(pixel.x), to_int(pixel.y), to_int(pixel.z));
    }
    fclose(file);
}