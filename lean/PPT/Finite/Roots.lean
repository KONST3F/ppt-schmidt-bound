import Std

/-!
Directed square-root bounds used by the finite certificate.  All computations
are rational.  The integer square root below is Lean's `Nat.sqrt`.
-/
namespace PPT.Finite

def scale : Nat := 100000000

def tick (r : Rat) : Nat := Nat.sqrt (scale * scale * r.num.natAbs / r.den)

def lo (r : Rat) : Rat := mkRat (tick r) scale

def hi (r : Rat) : Rat := mkRat (tick r + 1 : Nat) scale

private theorem cmp (n d : Nat) (hd : 0 < d) (r : Rat) (hr : 0 ≤ r) :
    mkRat n d ≤ r ↔ n * r.den ≤ d * r.num.natAbs := by
  have hd' := Int.natCast_pos.mpr hd
  have hq := Int.natCast_pos.mpr r.den_pos
  rw [← Rat.divInt_ofNat, Rat.le_iff_sub_nonneg]
  conv => lhs; rhs; lhs; rw [← Rat.num_divInt_den r]
  rw [Rat.divInt_sub_divInt _ _ (Int.ne_of_gt hq) (Int.ne_of_gt hd'),
    Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos hq hd'), Int.sub_nonneg,
    ← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul,
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr), Int.mul_comm r.num]

/-- Every square-root call with a nonnegative argument is enclosed by
    [lo r, hi r); the width is one unit in the eighth decimal place. -/
theorem root_enclosure (r : Rat) (hr : 0 ≤ r) :
    0 ≤ lo r ∧ lo r * lo r ≤ r ∧ r < hi r * hi r := by
  have hscale : 0 < scale := by decide
  have h2 := Nat.mul_pos hscale hscale
  refine ⟨?_, ?_, ?_⟩
  · rw [lo, ← Rat.divInt_ofNat,
        Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr hscale)]
    exact Int.natCast_nonneg _
  · rw [lo, Rat.mkRat_mul_mkRat, ← Int.natCast_mul, cmp _ _ h2 r hr]
    exact (Nat.le_div_iff_mul_le r.den_pos).mp (Nat.sqrt_le _)
  · rw [← Rat.not_le, hi, Rat.mkRat_mul_mkRat, ← Int.natCast_mul, cmp _ _ h2 r hr,
        Nat.not_le]
    exact (Nat.div_lt_iff_lt_mul r.den_pos).mp (Nat.lt_succ_sqrt _)

end PPT.Finite
