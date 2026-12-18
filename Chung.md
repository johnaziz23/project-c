# Five consecutive numbers are possible. Six are not.

[OEIS A381585](https://oeis.org/A381585) · [Question snapshot](https://github.com/oeis/oeisdata/blob/f18a7c94008e535ffaad9ba958205dc95e3faf75/seq/A381/A381585.seq) · [Lean proof](ProjectC/Chung.lean#L214) · [Digit rule check](CheckDigits.lean)

Amiram Eldar asks whether six consecutive positive integers can all be divisible by their own Chung–Graham digit sums. **The maximum run length is five.**

The [published example](https://oeis.org/A381585) starts at 57,744,971. Its five digit sums are 17, 18, 13, 14 and 15, each dividing its corresponding number. Lean verifies this example and excludes every run of length six.

## Digit blocks

Write $F_j$ for Fibonacci numbers with $F_0=0$ and $F_1=1$. The [Chung–Graham system](https://oeis.org/A381579) uses place values $F_2,F_4,F_6,\ldots=1,3,8,\ldots$ and digits 0, 1, 2. Two 2s must have a zero between them. Write $s(j)$ for the digit sum, so [A381581](https://oeis.org/A381581) tests whether $s(j)$ divides $j$.

Let $W_m$ list the sums for $0\le j<F_{2m+2}$. For example,

$$
W_2=(0,1,2,1,2,3,2,3).
$$

The key observation is that **equal digit sums two places apart must divide 2** if both numbers pass. This turns a short repetition into an obstruction.

To build $W_{m+1}$, put $B=F_{2m+2}$. The next place has value $B$. Its digit is 0, 1 or 2, and $F_{2m+4}=2B+F_{2m+1}$. Thus we concatenate

1. $W_m$,
2. $W_m$ with 1 added to every entry,
3. the first $F_{2m+1}$ entries of $W_m$ with 2 added.

For $m\ge2$, the first five entries of $W_m$ are $0,1,2,1,2$ and its last three are $m+1,m,m+1$. For the latter, the first $F_{2m+1}$ entries end in $m,m-1,m$. This auxiliary pattern starts with $2,1,2$ at $m=2$ and acquires 1 at each step because $F_{2m+3}=F_{2m+2}+F_{2m+1}$. The full block ends with this auxiliary pattern increased by 2 at the next step.

## Crossing a boundary

Take any six consecutive positions. Start in a block large enough to contain them and descend while they lie in one child. Higher digits contribute a fixed value $A$ to the numbers and a fixed sum $b$ to their digit sums. If $b=0$, then $A=0$.

In $W_2$ every six-position window contains positions 2, 4 and 5, indexed from zero. The first two force $b+2$ to divide 2, hence $b=A=0$. Position 5 fails since 3 does not divide 5.

Otherwise the window crosses a boundary. Absorb the leading digit of the left child into $A,b$. The left block has length $B$, and the right block begins at $M=A+B$ with one more unit of digit sum. Since $B\ge8$, the window crosses only one boundary.

* **At least three positions on the left.** The first and last of the final three have sum $b+m+1\ge3$. This is impossible two places apart.
* **One or two positions on the left.** The numbers $M+1$ and $M+3$ both have sum $b+2$, forcing $b=A=0$. Now $M=B$. If there is just one left position, $M+2$ and $M+4$ both have sum 3, again impossible.
* **Exactly two positions on the left.** We need $2\mid B+1$, $3\mid B+2$ and $m\mid B-2$. Thus $B$ is odd and $m$ is odd. Consequently $4\mid 2m+2$, so $3=F_4$ divides $F_{2m+2}=B$. This contradicts $3\mid B+2$.

These cases exclude six consecutive successes. [CheckDigits.lean](CheckDigits.lean) proves that the greedy digit calculation agrees with the digit and separation rules and restates the result using those rules directly.
