# The first ten thousand terms of the greedy square prime-factor sequence

## Original statement

The first ten thousand terms of the greedy sequence agree term by term with Robert Israel’s supplementary table.

## Source or original work

Robert Israel’s supplementary table for OEIS A367949, linked in revision fourteen of the entry.

## Definitions and assumptions

The sequence starts at one. Each next term is the least unused positive integer for which the sum of the distinct prime factors of the sum of the two consecutive terms is a square. The source table starts at index one and Lean starts at index zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lexicographic sequence with square sums of distinct prime factors

https://raw.githubusercontent.com/oeis/oeisdata/da8d37c6de95fccdc6caffee958a010bfd9172bc/seq/A367/A367949.seq

File SHA-256: ac14f77821f295331b73ba8331fb49044d111edace7044897443f48d7dfc9c9e

Robert Israel supplementary table, line 7

Table of n, a(n) for n = 1..10000
