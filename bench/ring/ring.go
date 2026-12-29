// ring.weir's in Go: `ring <tasks> <hops>`, its workers by GOMAXPROCS.
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

func arg(i int) int {
	n, err := strconv.Atoi(os.Args[i])
	if err != nil {
		panic(err)
	}
	return n
}

func main() {
	tasks, hops := arg(1), arg(2)
	k := tasks - 1
	links := make([]chan uint64, tasks)
	for i := range links {
		links[i] = make(chan uint64, 64)
	}
	start := time.Now()
	for i := range k {
		go func() {
			for v := range links[i] {
				links[i+1] <- v
			}
		}()
	}
	n := hops / tasks
	for range n {
		links[0] <- 1
		<-links[k]
	}
	fmt.Println(time.Since(start).Nanoseconds() / int64(n*tasks))
}
