module

public import Buchi.Ratios

@[expose] public section

namespace B5

/-- A common multiple of all signed parameters, including the extra factor 2 for a gap of 2. -/
def cap : Nat := 2^90 * 3^55 * 5^40 * 7^32

def covered (d r : Int) : Bool :=
  cap % r.natAbs != 0 || cap % (r+d).natAbs != 0 || (ratios d).contains r

def signs (z : Nat) (d : Int) : Bool :=
  covered d z && covered d (-(z : Int)) && covered d (z-d) && covered d (-(z : Int)-d)

def test (z : Nat) : Bool := signs z 1 && signs z 2

def grid (p q a b : Nat) : Bool :=
  (List.range (a+1)).all fun i =>
    (List.range (b+1)).all fun j =>
      test (p^i * q^j) && test (2 * (p^i * q^j))

set_option maxHeartbeats 1000000 in
theorem sieve2 : (List.range 91).all (fun i => test (2^i)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sieve35 : grid 3 5 55 40 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sieve37 : grid 3 7 55 32 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sieve57 : grid 5 7 40 32 = true := by decide +kernel

end B5
