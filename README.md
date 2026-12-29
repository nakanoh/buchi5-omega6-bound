# Five integer Büchi terms force six prime divisors

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Verification](.github/workflows/verify.yml)

Let $x,a$ be integers with $a\ne0$. Suppose each of $(x+i)^2+a$, for
$i=0,1,2,3,4$, is an integer square. Write $b=-a$ and let $\omega(b)$
count the distinct prime divisors of $b$. The Lean theorem
`Buchi5.omega6_bound` proves

$$
b>0,\qquad 100800\mid b,\qquad \omega(b)\ge6.
$$

For every prime $p\mid b$, with $e=v_p(b)$, it also proves

$$
p^e < 8c_p b^{4/21},\qquad c_2=8,\quad c_3=3,\quad c_p=1\ \text{for }p\ge5.
$$

There is **no height hypothesis** on the starting point, roots or shift.
This excludes every nonzero shift supported on at most five primes.
It leaves existence and nonexistence for six or more primes undecided.
It gives no complete solution of the five-term problem and makes no priority claim.

The input predicate agrees with the length-five specialization of
[`Buchi.IsBuchi` at the pinned Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/Buchi.lean).
The proof uses Lean and Mathlib and imports no Büchi result from that project.

## Proof guide

1. [Local](Buchi/Local.lean) excludes positive shifts using the spacing of integer
   squares. Reversing the interval if needed gives $x\ge0$. The square residue
   tests modulo $64,9,25,7$ force $100800\mid b$.
2. [Diff](Buchi/Diff.lean) takes successive differences of the identities
   $y_i^2=(x+i)^2-b$ for the nonnegative roots. For $y_0>0$, the signed fourth
   difference is a positive integer. The product identities yield
   $y_0^7\le15b^2+12by_0^2$. [Bounds](Buchi/Bounds.lean) also treats $y_0=0$
   and places either factor $U_i=x+i\pm y_i$ within $53b^{2/7}/20$ of $x+2$.
3. [Det](Buchi/Det.lean) expands the four-row determinant and proves its
   nonvanishing by a Vandermonde identity. [Prime](Buchi/Prime.lean) chooses
   four rows for each prime and uses divisibility of the cubic expression
   together with the interval bound. [RealPower](Buchi/RealPower.lean)
   converts the resulting 21st-power inequality to the displayed real bound.
4. Under the temporary assumption $\omega(b)\le5$, the required primes are
   $2,3,5,7$ with at most one additional prime $q$. Multiplication of the five
   inequalities leaves a positive exponent $1-5(4/21)=1/21$. Thus
   $b<786432^{21}$. [Size](Buchi/Size.lean) bounds the four fixed prime powers
   by $2^{89},3^{55},5^{40},7^{32}$ respectively.
5. [Select](Buchi/Select.lean) and [Factors](Buchi/Factors.lean) select
   indices $j-1,j,j+e$ with $1\le j\le3$ and $e\in\{1,2\}$, avoiding
   multiples of $q$ among the corresponding $x+i$. Halving the two even
   factors at each row gives positive $W_i,T_i$ with
   $W_i+T_i=x+i$, $4W_iT_i=b$ and $W_i\mid K$ for
   $K=2^{89}3^{55}5^{40}7^{32}$. If no extra prime occurs, one can use $q=11$
   with exponent zero.

### The finite step

For rows $(u,v)$ and $(w,t)$ at distance $d$, set $r=u-t$.
Then $r+d=w-v$. The equal products and the difference of sums give

$$
r(w-u)=du,\qquad (r+d)(w-u)=dw.
$$

Both $r$ and $r+d$ divide $2K$. At least one endpoint has absolute value
indivisible by four. If it misses any of $3,5,7$, it divides twice the
product of the other two fixed odd prime powers. Otherwise the opposite
endpoint is a signed power of two. [Sieve](Buchi/Sieve.lean) checks these
short grids by kernel reduction, and [Cover](Buchi/Cover.lean) proves that
the [lists](Buchi/Ratios.lean) contain every admissible signed parameter.

For the two spacings $1,e$, write $r,s$ for the parameters. The middle
row $(W,T)$ must satisfy

$$
rW-(r+1)T=r(r+1),\qquad (s+e)W-sT=s(s+e).
$$

[Triple](Buchi/Triple.lean) handles singular systems explicitly and recovers
integer candidates in the remaining cases. There are $46(46+59)=4830$
parameter pairs across both spacings. For every possible placement, square
residues modulo $37,53,13$ exclude a five-term extension.
[Exclusion](Buchi/Exclusion.lean) combines coverage and elimination.

The supplied research note in `accepted/Buchi/proof.md` uses a derivative
estimate and a two-row search through close smooth numbers. The formal proof
obtains the same estimate by integer differences and replaces that search
with the three-row argument above. The original Python certificate and its
counts are independent checks. No external computation is a proof premise.

## Reproduce

Use the Lean release in `lean-toolchain` with the pinned `lake-manifest.json`.
On Linux install Bubblewrap, Git and Python with PyYAML. The workflow includes
the dedicated Ubuntu 24.04 AppArmor profile. From a clean checkout, run

```bash
sha256sum -c SHA256SUMS
python3 scripts/verify.py
mapfile -t mods < <(sed -n 's/^public import \(Mathlib\..*\)$/\1/p' Buchi/*.lean Challenge.lean Solution.lean | sort -u)
lake exe cache get "${mods[@]}"
lake --wfail build
lake env bash scripts/replay.sh
printf '%s\n' 'module' 'import Solution' '#print axioms Buchi5.omega6_bound' | lake env lean --stdin
ulimit -s 262144
lake comparator
```

The replay script runs `leanchecker` in a fresh process for each proof module
and stops on the first failure.

The independent statement in `Challenge.lean` has one intentional Comparator
placeholder. All proof modules are in `Buchi/` and `Solution.lean`. They do
not import the challenge. The only permitted axioms are `propext`,
`Quot.sound` and `Classical.choice`.

## License

Copyright 2026 Hirofumi Nakano. Licensed under [Apache-2.0](LICENSE).
