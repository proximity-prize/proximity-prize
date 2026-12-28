import ProximityPrize.SubmissionLower.FibreTables



import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.WideEleven
set_option Elab.async false




set_option linter.all false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Fibre.Ledger
open Finset


structure ElevenRates where
  z8 : ℕ
  q8 : ℕ
  q9 : ℕ
  q10 : ℕ

def elevenEarly : ElevenRates := ⟨1,1541366,1673444,1912300⟩
def elevenLate : ElevenRates := ⟨2,1620000,1673444,1849776⟩

structure ElevenDual where
  lo : ℕ
  hi : ℕ
  extra : ℕ
  eight : ℕ
  nine : ℕ
  ten : ℕ
  lowD : ℕ
  highD : ℕ
  off : ℤ
  on : ℤ
  hit : V
  disc : V
  mix : Pairs

def ElevenDual.geometry (w : ElevenDual) : Dual :=
  ⟨0, 0, 0, 0, w.hit, w.disc, w.mix⟩

def extraOrder (offset a R zz : ℕ) : ℕ :=
  if a < R then 0 else a - R + if offset + (a-6) < zz then 1 else 0

def site (v : ElevenRates) (w : ElevenDual) (e r z : V) (a t : ℕ) : ℕ :=
  w.extra * extraOrder v.z8 a (dot e r) (dot e z) +
  w.eight * (6-a) + w.nine * (7-a) + w.ten * (8-a) +
  dot w.disc (polarTerm r z) + pairCost w.mix r +
  dot w.hit (r.map (t * ·))

def elevenLocal (rate : ElevenRates) (e m : V) (w : ElevenDual) : Bool :=
  (rows m).all fun (r,z) =>
    (List.range 9).all fun a =>
      decide (w.off ≤ (site rate w e r z a 0 : ℤ)) &&
      decide (w.on ≤ (site rate w e r z a 1 : ℤ))

def elevenCheck (rate : ElevenRates) (e m : V) (w : ElevenDual) : Bool :=
  let u := expenses m w.geometry
  let v := e.map (w.extra * ·)
  decide (w.hi+w.eight+w.nine+w.ten ≥ w.lo+w.extra) &&
  decide (w.extra*(2+dot e m)+w.highD ≥
    8*w.eight+9*w.nine+10*w.ten+fixed m w.geometry+w.lowD) &&
  (decide (u.a ≤ v.a) && decide (u.b ≤ v.b) && decide (u.c ≤ v.c) && decide (u.d ≤ v.d)) &&
  decide (w.off*83800 + w.on*178344 >
    -(w.lo:ℤ)*1441781+w.hi*1673444+
    w.eight*((rate.q8:ℤ)-8*132078)+w.nine*((rate.q9:ℤ)-9*132078)+
    w.ten*((rate.q10:ℤ)-10*132078) - w.lowD*131071+w.highD*132078) &&
  elevenLocal rate e m w

variable {rate : ElevenRates} {ι : Type} [Fintype ι] {d L : ℕ} {e m c : V} {w : ElevenDual}
  {t a : ι → ℕ} {r z : ι → V}

def ElevenInputs (rate : ElevenRates) (d L : ℕ) (e m c : V) (a : ι → ℕ) (r z : ι → V) : Prop :=
  (∀ i, a i ≤ 8) ∧
  (∑ i, extraOrder rate.z8 (a i) (dot e (r i)) (dot e (z i))) + (2+dot e m)*d+dot e c ≤ L ∧
  L + (∑ i, (6-a i)) + 8*132078 ≤ rate.q8 + 8*d ∧
  L + (∑ i, (7-a i)) + 9*132078 ≤ rate.q9 + 9*d ∧
  L + (∑ i, (8-a i)) + 10*132078 ≤ rate.q10 + 10*d

theorem Totals.elevenSum (ht : Totals d t m c r z) (ha : ∀ i, a i ≤ 8)
    (hw : elevenLocal rate e m w = true) :
    w.off*83800 + w.on*178344 ≤
    (w.extra * (∑ i, extraOrder rate.z8 (a i) (dot e (r i)) (dot e (z i))) +
      w.eight * (∑ i, (6-a i)) + w.nine * (∑ i, (7-a i)) + w.ten * (∑ i, (8-a i)) +
      fixed m w.geometry * d + dot (expenses m w.geometry) c : ℕ) := by
  classical
  have hterm (i : ι) :
      ((1-t i : ℕ) : ℤ)*w.off + (t i : ℤ)*w.on ≤ (site rate w e (r i) (z i) (a i) (t i) : ℤ) := by
    have hv : fits m (r i) (z i) := ⟨ht.sa.1 i,ht.sb.1 i,ht.sc.1 i,ht.sd.1 i⟩
    have hrow := List.all_eq_true.mp hw _ (in_rows hv)
    have hl := List.all_eq_true.mp hrow _ (List.mem_range.mpr (Nat.lt_succ_of_le (ha i)))
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hl
    rcases ht.bits i with h|h
    · simpa [h] using hl.1
    · simpa [h] using hl.2
  have hsum := sum_le_sum (s := univ) (fun i _ => hterm i)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum, ht.on, ht.off,
    ← Nat.cast_sum] at hsum
  have hn : (↑(83800:ℕ):ℤ) = 83800 := rfl
  have hj : (↑(178344:ℕ):ℤ) = 178344 := rfl
  rw [hn, hj, mul_comm (83800:ℤ), mul_comm (178344:ℤ)] at hsum
  refine hsum.trans (Int.ofNat_le.mpr ?_)
  simp only [site, dot, polarTerm, pairCost, V.map, sum_add_distrib, ← mul_sum]
  have cert := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (le_refl
      (w.extra * (∑ i, extraOrder rate.z8 (a i) (dot e (r i)) (dot e (z i))) +
      w.eight * (∑ i, (6-a i)) + w.nine * (∑ i, (7-a i)) + w.ten * (∑ i, (8-a i))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.disc.a ht.sa.2.2) (Nat.mul_le_mul_left w.disc.b ht.sb.2.2)) (Nat.mul_le_mul_left w.disc.c ht.sc.2.2)) (Nat.mul_le_mul_left w.disc.d ht.sd.2.2)))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.mix.ab ht.ab) (Nat.mul_le_mul_left w.mix.ac ht.ac)) (Nat.mul_le_mul_left w.mix.ad ht.ad)) (Nat.mul_le_mul_left w.mix.bc ht.bc)) (Nat.mul_le_mul_left w.mix.bd ht.bd)) (Nat.mul_le_mul_left w.mix.cd ht.cd)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.hit.a ht.sa.2.1) (Nat.mul_le_mul_left w.hit.b ht.sb.2.1)) (Nat.mul_le_mul_left w.hit.c ht.sc.2.1)) (Nat.mul_le_mul_left w.hit.d ht.sd.2.1))
  refine le_trans cert ?_
  unfold fixed expenses pairCost polarTerm dot ElevenDual.geometry
  dsimp
  ring_nf
  exact le_rfl

theorem Totals.elevenFalse (ht : Totals d t m c r z) (hin : ElevenInputs rate d L e m c a r z)
    (hL : 1441781 ≤ L) (hU : L ≤ 1673444) (hdL : 131071 ≤ d) (hdU : d ≤ 132078)
    (hw : elevenCheck rate e m w = true) : False := by
  simp only [elevenCheck,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hcoeffL,hcoeffD⟩,hcoeffC⟩,hmargin⟩,hloc⟩ := hw
  obtain ⟨ha,hE,h8,h9,h10⟩ := hin
  have all := ht.elevenSum ha hloc
  obtain ⟨⟨⟨hca,hcb⟩,hcc⟩,hcd⟩ := hcoeffC
  have hmC : dot (expenses m w.geometry) c ≤ w.extra * dot e c := by
    unfold dot
    simp only [V.map] at hca hcb hcc hcd
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,
      ← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right c.a hca) (Nat.mul_le_mul_right c.b hcb))
      (Nat.mul_le_mul_right c.c hcc)) (Nat.mul_le_mul_right c.d hcd)
  have hmL := Nat.mul_le_mul_right L hcoeffL
  have hmD := Nat.mul_le_mul_right d hcoeffD
  have hE' := Nat.mul_le_mul_left w.extra hE
  have h8' := Nat.mul_le_mul_left w.eight h8
  have h9' := Nat.mul_le_mul_left w.nine h9
  have h10' := Nat.mul_le_mul_left w.ten h10
  have hc1 := Nat.mul_le_mul_left w.lo hL
  have hc2 := Nat.mul_le_mul_left w.hi hU
  have hc3 := Nat.mul_le_mul_left w.lowD hdL
  have hc4 := Nat.mul_le_mul_left w.highD hdU
  zify at hmC hmL hmD hE' h8' h9' h10' hc1 hc2 hc3 hc4
  push_cast at all hmC hmL hmD hE' h8' h9' h10' hc1 hc2 hc3 hc4 hmargin
  linarith only [all,hmC,hmL,hmD,hE',h8',h9',h10',hc1,hc2,hc3,hc4,hmargin]
end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Aster71.Fibre.Ledger

def elevenDualsEarly : List ElevenDual := [
  ⟨0, 0, 1, 0, 1, 0, 0, 7, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 6, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 10, 2, 8, 0, 0, 0, 22, 22, ⟨0, 0, 0, 0⟩, ⟨0, 0, 7, 0⟩, ⟨0, 0, 0, 4, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 3, 5, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 1, 0, 4, ⟨0, 0, 4, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 8, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 6, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 3, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 3, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 3, 0, 0, 9, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 4, 1, 0, 3, 0, 10, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0, 1, 3, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩⟩,
  ⟨0, 0, 6, 0, 6, 0, 0, 16, 22, 22, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 8, 9, 0, 0, 0, 0, 16, 16, ⟨0, 0, 0, 0⟩, ⟨0, 8, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 2, 7, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 2, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 3, 0, 0, 10, 13, 13, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 4, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 6, 2, 4, 0, 0, 20, 26, 26, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 8, 0, 5, 3, 0, 23, 31, 31, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 2, 0, 10, 0, 0⟩⟩,
  ⟨0, 0, 12, 4, 8, 0, 0, 22, 38, 38, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 4, 3, 0, 1, 0, 0, 8, 10, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 6, 0, 0⟩⟩,
  ⟨0, 0, 6, 0, 0, 6, 0, 20, 26, 26, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 2, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 12, 9, 3, 0, 0, 42, 54, 54, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 5, 0, 5, 0, 0, 14, 19, 19, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 3, 0, 4, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 0, 2, 0, 5, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 4, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 6, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 35, 7, 0, 28, 0, 86, 132, 132, ⟨0, 0, 0, 0⟩, ⟨4, 11, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 8, 6, 0, 2, 0, 0, 18, 18, ⟨0, 0, 0, 0⟩, ⟨1, 7, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 3, 5, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 1, 0, 4, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 7, 1, 6, 0, 0, 32, 35, 35, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 12, 8, 4, 0, 0, 36, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 28, 9, 0, 19, 0, 62, 102, 102, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨0, 7, 0, 44, 0, 0⟩⟩,
  ⟨0, 0, 21, 1, 20, 0, 0, 50, 72, 72, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 23, 0, 23, 0, 0, 76, 99, 99, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨16, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 9, 1, 8, 0, 0, 37, 41, 41, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 40, 25, 15, 0, 0, 100, 140, 140, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 56, 22, 0, 34, 0, 88, 178, 178, ⟨0, 0, 0, 0⟩, ⟨5, 34, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 39, 2, 37, 0, 0, 104, 145, 145, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨21, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 2, 0, 0, 3, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 11, 1, 0, 10, 0, 50, 55, 55, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 59, 39, 0, 20, 0, 132, 195, 195, ⟨0, 0, 0, 0⟩, ⟨4, 0, 0, 0⟩, ⟨15, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 56, 9, 32, 15, 0, 122, 190, 190, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨23, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 13, 1, 0, 12, 0, 53, 59, 59, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 16, 11, 0, 5, 0, 25, 45, 45, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 15, 3, 0, 12, 0, 50, 59, 59, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 17, 5, 0, 12, 0, 45, 59, 59, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 2, 0, 0, 0, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 5, 0, 0⟩⟩,
  ⟨0, 0, 4, 4, 0, 0, 0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 3, 1, 5, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 2, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 8, 10, 10, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 6, 0, 6, 0, 0, 20, 26, 26, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨9, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 2, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 5, 1, 4, 0, 0, 16, 21, 21, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 12, 0, 12, 0, 0, 6, 30, 30, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 7, 2, 5, 0, 0, 15, 23, 23, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 2, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0, 1, 3, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 24, 0, 22, 0, 0, 0, 66, 66, ⟨0, 0, 0, 0⟩, ⟨11, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0, 2, 3, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 12, 11, 0, 0, 0, 0, 32, 32, ⟨0, 0, 0, 0⟩, ⟨16, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 6, 3, 7, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 3, 8, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 2, 8, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 4, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 3, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

def elevenDualsLate : List ElevenDual := [
  ⟨0, 0, 1, 0, 0, 1, 0, 8, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0⟩⟩,
  ⟨0, 1, 13, 0, 8, 4, 0, 7, 38, 38, ⟨0, 0, 0, 0⟩, ⟨0, 0, 11, 0⟩, ⟨4, 0, 0, 6, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 3, 5, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 0, 2, 0, 8, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 0, 2, 0, 8, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 2, 0, 3, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 1, 1, 0, 4, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 1, 7, 0, 0, 6, 0, 15, 30, 30, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 4, 0, 0, 4, 0, 12, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 0, 2, 0, 8, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 8, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 2, 2, 4, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 6, 0, 1, 5, 0, 21, 27, 27, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 4, 2, 2, 0, 0, 0, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 2, 7, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 2, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 0, 3, 0, 20, 20, 20, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 0, 3, 0, 11, 14, 14, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 8, 0, 5, 3, 0, 29, 37, 37, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 0, 0, 4, 0, 3, 18, 18, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨0, 2, 0, 4, 0, 0⟩⟩,
  ⟨0, 3, 15, 0, 0, 12, 0, 16, 58, 58, ⟨0, 0, 0, 0⟩, ⟨5, 6, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 1, 1, 0, 4, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 5, 0, 0⟩⟩,
  ⟨0, 0, 6, 0, 0, 6, 0, 20, 26, 26, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 5, 1, 0, 4, 0, 29, 30, 30, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 0, 2, 0, 9, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 4, 0, 0, 4, 0, 14, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 3, 1, 0, 2, 0, 5, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 4, 0, 0⟩⟩,
  ⟨0, 1, 25, 0, 14, 10, 0, 71, 104, 104, ⟨0, 0, 0, 0⟩, ⟨3, 11, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 0, 0, 4, 0, 3, 18, 18, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 0, 0, 4, 0, 15, 24, 24, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 0, 0, 4, 0, 3, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 3, 5, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 13, 1, 0, 12, 0, 60, 64, 64, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 0, 3, 0, 9, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 19, 1, 14, 4, 0, 48, 68, 68, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 28, 0, 0, 24, 0, 84, 124, 124, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨21, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 9, 1, 0, 8, 0, 45, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 15, 0, 0, 14, 0, 55, 68, 68, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 9, 0, 4, 4, 0, 9, 28, 28, ⟨0, 0, 0, 0⟩, ⟨1, 6, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 45, 2, 0, 43, 0, 171, 183, 183, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨27, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 35, 3, 28, 4, 0, 81, 120, 120, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 11, 1, 0, 10, 0, 50, 54, 54, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 33, 2, 0, 31, 0, 122, 134, 134, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 18, 3, 0, 15, 0, 60, 59, 71, ⟨0, 12, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 13, 0, 0, 12, 0, 45, 58, 58, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 91, 11, 4, 76, 0, 275, 326, 326, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 15, 1, 0, 14, 0, 54, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 17, 3, 0, 14, 0, 49, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 6, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 1, 3, 3, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 0, 3, 0, 10, 13, 13, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 5, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 1, 5, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 8, 10, 10, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, 0, 0, 2, 0, 8, 8, 10, ⟨0, 2, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 2, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 3, 0, 1, 2, 0, 11, 14, 14, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 10, 1, 0, 9, 0, 36, 31, 46, ⟨0, 15, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 7, 0, 2, 5, 0, 22, 28, 28, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 8, 5, 8, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 2, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 4, 5, 5, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 24, 9, 4, 9, 0, 0, 66, 66, ⟨0, 0, 0, 0⟩, ⟨11, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 3, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 1, 3, 3, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 15, 0, 0, 11, 0, 0, 51, 51, ⟨0, 0, 0, 0⟩, ⟨20, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 4, 8, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 3, 8, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 2, 8, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 7, 1, 8, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 3, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]


def checkTripleEleven (rate : ElevenRates) : List (V × V) → List ElevenDual → Bool
  | [], [] => true
  | (e,m)::ss, w::ws => elevenCheck rate e m w && checkTripleEleven rate ss ws
  | _,_ => false

theorem elevenEarlyChecked : checkTripleEleven elevenEarly (shapes 9) elevenDualsEarly = true := by decide +kernel
theorem elevenLateChecked : checkTripleEleven elevenLate (shapes 9) elevenDualsLate = true := by decide +kernel

theorem elevenFind {rate : ElevenRates} {ss : List (V × V)} {ws : List ElevenDual} {e m : V}
    (hc : checkTripleEleven rate ss ws = true) (hm : (e,m) ∈ ss) :
    ∃ w, elevenCheck rate e m w = true := by
  induction ss generalizing ws with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases ws with _|⟨w,ws⟩
    · cases hd
      simp [checkTripleEleven] at hc
    obtain ⟨ev,mv⟩ := hd
    simp only [checkTripleEleven,Bool.and_eq_true,List.mem_cons] at hc hm
    rcases hm with h|h
    · cases h
      exact ⟨w,hc.1⟩
    · exact ih hc.2 h
end Aster71.Fibre.Ledger
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Fibre.Ledger
open Finset
open scoped Classical

variable {ι k : Type} [Fintype ι] [Field k]
  {d L : ℕ} {rate : ElevenRates} {pin msg : ι → k} {t a : ι → ℕ} {A : Aster71.Fibre.B k}

theorem Model.elevenExtra (F : Model d 9 L pin msg t A)
    (hord : ∀ i, a i ≤ ord (pin i) (msg i) A)
    (htop : ∀ i, ord (pin i) (msg i) A = a i →
      top (pin i) (msg i) A ≤ rate.z8 + (a i-6)) :
    (∑ i, extraOrder rate.z8 (a i) (dot F.e (F.r i)) (dot F.e (F.z i))) +
      (2+dot F.e F.m)*d + dot F.e F.c ≤ L := by
  have hsite (i : ι) : extraOrder rate.z8 (a i) (dot F.e (F.r i)) (dot F.e (F.z i)) ≤ F.v i := by
    have ho := hord i
    rw [F.orders i] at ho
    unfold extraOrder
    split
    · omega
    split
    · have hno : ord (pin i) (msg i) A ≠ a i := by
        intro he
        have h := le_trans (F.tops i) (htop i he)
        omega
      rw [F.orders i] at hno
      omega
    · omega
  have hs := sum_le_sum (s := univ) (fun i _ => hsite i)
  have hh := F.height
  omega

theorem Model.elevenClaim (F : Model d 9 L pin msg t A)
    {ws : List ElevenDual} (hc : checkTripleEleven rate (shapes 9) ws = true) (hL : 1441781 ≤ L)
    (hU : L ≤ 1673444) (hdL : 131071 ≤ d) (hdU : d ≤ 132078)
    (ha : ∀ i, a i ≤ 8)
    (hord : ∀ i, a i ≤ ord (pin i) (msg i) A)
    (htop : ∀ i, ord (pin i) (msg i) A = a i →
      top (pin i) (msg i) A ≤ rate.z8+(a i-6)) :
    rate.q8 + 8*d < L + (∑ i, (6-a i)) + 8*132078 ∨
    rate.q9 + 9*d < L + (∑ i, (7-a i)) + 9*132078 ∨
    rate.q10 + 10*d < L + (∑ i, (8-a i)) + 10*132078 := by
  by_contra! h
  obtain ⟨w,hw⟩ := elevenFind hc F.key
  exact F.totals.elevenFalse ⟨ha,F.elevenExtra hord htop,h.1,h.2.1,h.2.2⟩ hL hU hdL hdU hw

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
local notation "dvdRight" => dvd_mul_of_dvd_right
local notation "dvdLeft" => dvd_mul_of_dvd_left
local notation "dvdAdd" => dvd_add
local notation "divPart" => partial_local
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Pr6000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))
local notation "Pr7000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))
local notation "Pr9200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "Pr3020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))
local notation "Pr3011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q))))
local notation "Pr3002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 q))))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr2111" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 3 q))))
local notation "Pr2030" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 (divPart 2 q))))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr1301" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr0410" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "Dr5000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrB000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "DrA010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))))
local notation "Dr9020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr8120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr7310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr4001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))
local notation "Dr3200" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3101" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "Dr3011" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))
local notation "Dr3002" q:max => pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr2201" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "Dr1400" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1410" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "Dr0500" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr0600" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideLateDrop2x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^8 * T ((Dr8030 H))) =
    (-504*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (2268*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (7*z^1) * (Dr9200 (T H)) +
    (-3*z^0) * (Dr8300 (T H)) + z^9 * (-4*z^5*T (DrB000 H) +
    -39*z^4*T (DrA100 H) +
    -168*z^3*T (Dr9200 H) +
    -420*z^2*T (Dr8300 H) +
    -672*z^1*T (Dr7400 H) +
    -714*z^0*T (Dr6500 H) +
    10*z^3*T (DrA010 H) +
    108*z^2*T (Dr9110 H) +
    504*z^1*T (Dr8210 H) +
    1344*z^0*T (Dr7310 H) +
    8*z^1*T (Dr9020 H) +
    36*z^0*T (Dr8120 H)) := by
    rw [expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  have eq : (14:Form k) * (z^6 * T (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) =
    (49*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (9*z^0) * (Dr8001 (T H)) +
    (-15*z^2) * (Dr8100 (T H)) +
    (18*z^1) * (Dr7200 (T H)) +
    (-7*z^0) * (Dr6300 (T H)) + z^8 * (-5*z^4*T (Dr9000 H) +
    -36*z^3*T (Dr8100 H) +
    -105*z^2*T (Dr7200 H) +
    -154*z^1*T (Dr6300 H) +
    -105*z^0*T (Dr5400 H) +
    12*z^1*T (Dr7110 H) +
    42*z^0*T (Dr6210 H) +
    12*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop3x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (15 * (Dr6410 H) + 18 * (Dr7220 H) + 4 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^7 * T (15 * (Dr6410 H) + 18 * (Dr7220 H) + 4 * (Dr8030 H))) =
    (-84*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (624*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (32*z^7) * T (iter 0 0 ((Dr8030 H))) +
    (1*z^0) * (Dr9200 (T H)) + z^8 * (-1*z^5*T (DrB000 H) +
    -9*z^4*T (DrA100 H) +
    -36*z^3*T (Dr9200 H) +
    -84*z^2*T (Dr8300 H) +
    -126*z^1*T (Dr7400 H) +
    -126*z^0*T (Dr6500 H) +
    4*z^3*T (DrA010 H) +
    36*z^2*T (Dr9110 H) +
    144*z^1*T (Dr8210 H) +
    336*z^0*T (Dr7310 H) +
    -4*z^1*T (Dr9020 H) +
    -36*z^0*T (Dr8120 H)) := by
    rw [expand00000000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^7 * T ((Dr4410 H))) =
    (28*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (2*z^1) * (Dr8001 (T H)) +
    (8*z^0) * (Dr7101 (T H)) +
    (-5*z^3) * (Dr8100 (T H)) + z^9 * (-5*z^4*T (Dr9000 H) +
    -32*z^3*T (Dr8100 H) +
    -84*z^2*T (Dr7200 H) +
    -112*z^1*T (Dr6300 H) +
    -70*z^0*T (Dr5400 H) +
    6*z^2*T (Dr8010 H) +
    32*z^1*T (Dr7110 H) +
    56*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop4x1 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5410 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop4x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6410 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop5x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz4 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1344) (by decide) (by decide))
  have eq : (1344:Form k) * (z^7 * T ((Dr5220 H))) =
    (644*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (448*z^7) * T (iter 0 0 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-8960*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (-67*z^1) * (Dr8001 (T H)) +
    (416*z^0) * (Dr7101 (T H)) +
    (-240*z^2) * (Dr7200 (T H)) +
    (56*z^0) * (Dr5400 (T H)) + z^9 * (-165*z^4*T (Dr9000 H) +
    -976*z^3*T (Dr8100 H) +
    -2380*z^2*T (Dr7200 H) +
    -2968*z^1*T (Dr6300 H) +
    -1750*z^0*T (Dr5400 H) +
    320*z^2*T (Dr8010 H) +
    1344*z^1*T (Dr7110 H) +
    1792*z^0*T (Dr6210 H) +
    -384*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000011 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop5x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=48) (by decide) (by decide))
  have eq : (48:Form k) * (z^7 * T ((Dr6220 H))) =
    (140*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-96*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-16*z^7) * T (iter 0 1 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (10*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    (-18*z^2) * (Dr9100 (T H)) +
    (21*z^1) * (Dr8200 (T H)) +
    (-8*z^0) * (Dr7300 (T H)) + z^9 * (-5*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    -40*z^3*T (Dr9100 H) +
    -132*z^2*T (Dr8200 H) +
    -224*z^1*T (Dr7300 H) +
    -182*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    12*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    48*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop5x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^7 * T ((Dr7220 H))) =
    (-15*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (-4*z^7) * T (iter 0 0 ((Dr8030 H))) +
    (1*z^7) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop6x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^5 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) =
    (28*z^1) * (Dr6001 (T H)) +
    (16*z^4) * (Dr7000 (T H)) +
    (-42*z^0) * (Dr5101 (T H)) +
    (-112*z^3) * (Dr6100 (T H)) +
    (210*z^2) * (Dr5200 (T H)) +
    (35*z^0) * (Dr3400 (T H)) +
    (-140*z^1) * (Dr4300 (T H)) + z^8 * (5*z^3*T (Dr7000 H) +
    7*z^2*T (Dr6100 H) +
    -21*z^1*T (Dr5200 H) +
    -35*z^0*T (Dr4300 H) +
    -28*z^1*T (Dr6010 H) +
    -84*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop6x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (30*z^6) * T (iter 0 0 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop6x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop6x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^6 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H))) =
    (3*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (-30*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (-20*z^6) * T (iter 0 0 ((Dr8030 H))) +
    (5*z^6) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) =
    (63*z^2) * (Dr6001 (T H)) +
    (20*z^5) * (Dr7000 (T H)) +
    (-168*z^1) * (Dr5101 (T H)) +
    (-175*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (420*z^3) * (Dr5200 (T H)) +
    (140*z^1) * (Dr3400 (T H)) +
    (-385*z^2) * (Dr4300 (T H)) + z^10 * (1*z^2*T (Dr7000 H) +
    14*z^1*T (Dr6100 H) +
    21*z^0*T (Dr5200 H) +
    14*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop7x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^7 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H))) =
    (2*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (5*z^7) * T (iter 0 0 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-45*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (-30*z^7) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop7x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^7 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (2*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-45*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (5*z^7) * T (iter 0 1 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-30*z^7) * T (iter 0 1 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop7x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^7 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (3*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (-30*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (10*z^7) * T (iter 0 0 ((Dr8030 H))) +
    (5*z^7) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^5 * T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) =
    (30*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (4*z^5) * (Dr6000 (T H)) +
    (-90*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-6*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (60*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-54*z^4) * (Dr5100 (T H)) +
    (45*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (150*z^3) * (Dr4200 (T H)) +
    (-140*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (1*z^2*T (Dr6000 H) +
    12*z^1*T (Dr5100 H) +
    15*z^0*T (Dr4200 H) +
    12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr5001 h₀) _) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop8x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (10*z^7) * T (iter 0 0 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-120*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (-90*z^7) * T (iter 0 0 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop8x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H))) =
    (1*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-120*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (10*z^7) * T (iter 0 1 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-90*z^7) * T (iter 0 1 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop8x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (-45*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (20*z^7) * T (iter 0 0 ((Dr8030 H))) +
    (5*z^7) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop9x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((Dr0410 H) + 4 * (Dr1220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^5 * T ((Dr0410 H) + 4 * (Dr1220 H))) =
    (18*z^0) * (Dr3002 (T H)) +
    (15*z^3) * (Dr4001 (T H)) +
    (-6*z^1) * (Dr0500 (T H)) +
    (-28*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (-12*z^1) * (Dr3011 (T H)) +
    (-84*z^2) * (Dr3101 (T H)) +
    (78*z^1) * (Dr2201 (T H)) +
    (3*z^0) * (Dr0410 (T H)) +
    (42*z^2) * (Dr1400 (T H)) +
    (3*z^4) * (Dr4010 (T H)) +
    (-18*z^5) * (Dr4100 (T H)) +
    (2*z^0) * (Dr2030 (T H)) +
    (12*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    (-92*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (78*z^4) * (Dr3200 (T H)) +
    (-6*z^0) * (Dr1220 (T H)) + z^10 * (-5*z^1*T (Dr5000 H) +
    -8*z^0*T (Dr4100 H)) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00111 α β hi,expand00011 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr3002 h₀) _) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 (divPart 2 h₀))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop9x2 (hi : Raw.index H≤6) (hz6 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz8 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr2410 H) + 4 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr2410 H) + 4 * (Dr3220 H))) =
    (3*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-4*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (1*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop9x3 (hi : Raw.index H≤6) (hz6 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz8 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr3410 H) + 4 * (Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr3410 H) + 4 * (Dr4220 H))) =
    (3*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-4*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (1*z^6) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop9x4 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr4410 H) + 4 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4410 H) + 4 * (Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (4*z^6) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop9x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr5410 H) + 4 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H) + 4 * (Dr6220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (4*z^6) * T (iter 0 1 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop9x6 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr6410 H) + 4 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=9) (by decide) (by decide))
  have eq : (9:Form k) * (z^6 * T ((Dr6410 H) + 4 * (Dr7220 H))) =
    (-21*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (-8*z^6) * T (iter 0 0 ((Dr8030 H))) +
    (2*z^6) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x0 (hi : Raw.index H≤6) (hz9 : ((Dr0410 H) + 4 * (Dr1220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((Dr2030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^5 * T ((Dr2030 H))) =
    (12*z^5) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (-8*z^0) * (Dr3002 (T H)) +
    (-5*z^3) * (Dr4001 (T H)) +
    (2*z^1) * (Dr0500 (T H)) +
    (8*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (12*z^1) * (Dr3011 (T H)) +
    (24*z^2) * (Dr3101 (T H)) +
    (-18*z^1) * (Dr2201 (T H)) +
    (-1*z^0) * (Dr0410 (T H)) +
    (-15*z^2) * (Dr1400 (T H)) +
    (-1*z^4) * (Dr4010 (T H)) +
    (6*z^5) * (Dr4100 (T H)) +
    (2*z^0) * (Dr2030 (T H)) +
    (-12*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    (-6*z^2) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (28*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-26*z^4) * (Dr3200 (T H)) +
    (4*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) + z^10 * (2*z^1*T (Dr5000 H) +
    3*z^0*T (Dr4100 H)) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr3002 h₀) _)) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x2 (hi : Raw.index H≤6) (hz6 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^6 * T ((Dr4030 H))) =
    (-1*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (1*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x3 (hi : Raw.index H≤6) (hz6 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^6 * T ((Dr5030 H))) =
    (-1*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (1*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x4 (hi : Raw.index H≤6) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^6 * T ((Dr6030 H))) =
    (1*z^6) * T (iter 0 0 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-15*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-18*z^6) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^6 * T ((Dr7030 H))) =
    (-15*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (1*z^6) * T (iter 0 1 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-18*z^6) * T (iter 0 1 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop10x6 (hi : Raw.index H≤6) (hz2 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr8030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr8030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T ((D1122 H))) =
    (-6*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    (3*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    (24*z^1) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    (-12*z^2) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    (-4*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    (-24*z^0) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    (-8*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-12*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (-12*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) + z^10 * (1*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand0111 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀)))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 2 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop11x4 (hi : Raw.index H≤6) (hz6 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz8 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=4620) (by decide) (by decide))
  have eq : (4620:Form k) * (z^7 * T ((Dr4220 H))) =
    (210*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1064*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (308*z^7) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-183*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    (162*z^5) * (Dr8000 (T H)) +
    (756*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    (-555*z^4) * (Dr7100 (T H)) +
    (-630*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    (420*z^3) * (Dr6200 (T H)) +
    (21*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * (9*z^3*T (Dr8000 H) +
    -99*z^2*T (Dr7100 H) +
    -441*z^1*T (Dr6200 H) +
    -483*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    -228*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    -588*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop11x5 (hi : Raw.index H≤6) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop11x6 (hi : Raw.index H≤6) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6220 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop11x7 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr8030 H))=0) (hz3 : (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^7 * T ((Dr7220 H))) =
    (-15*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (-4*z^7) * T (iter 0 0 ((Dr8030 H))) +
    (1*z^7) * T (iter 0 2 (15 * (Dr4410 H) + 18 * (Dr5220 H) + 4 * (Dr6030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideLateDrop12x0 (hi : Raw.index H≤6) (hz9 : ((Dr0410 H) + 4 * (Dr1220 H))=0) (hz10 : ((Dr2030 H))=0) (hz11 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr3002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  have eq : (1440:Form k) * (z^4 * T ((Dr3002 H))) =
    (-20*z^4) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (80*z^4) * T (iter 0 0 ((Dr2030 H))) +
    (200*z^4) * T (iter 0 1 ((D1122 H))) +
    (10*z^2) * (Dr4001 (T H)) +
    (-3*z^0) * (Dr0500 (T H)) +
    (-80*z^0) * (Dr3011 (T H)) +
    (40*z^1) * (Dr3101 (T H)) +
    (-30*z^0) * (Dr2201 (T H)) +
    (10*z^1) * (Dr1400 (T H)) +
    (-10*z^4) * (Dr4100 (T H)) +
    (40*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) + z^8 * (23*z^2*T (Dr5000 H) +
    50*z^1*T (Dr4100 H) +
    30*z^0*T (Dr3200 H) +
    -10*z^0*T (Dr4010 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00001 α β hi,expand00022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideLateDrop13x0 (hi : Raw.index H≤6) (hz8 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz9 : ((Dr0410 H) + 4 * (Dr1220 H))=0) (hz10 : ((Dr2030 H))=0) (hz11 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
  have eq : (1260:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
    (-3*z^5) * T (iter 0 0 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (70*z^5) * T (iter 0 1 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (280*z^5) * T (iter 0 1 ((Dr2030 H))) +
    (350*z^5) * T (iter 0 2 ((D1122 H))) +
    (-2*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (3*z^5) * (Dr6000 (T H)) +
    (-70*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    (90*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-8*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-60*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-16*z^4) * (Dr5100 (T H)) +
    (25*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (35*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (-10*z^3) * (Dr4200 (T H)) + z^9 * (13*z^2*T (Dr6000 H) +
    30*z^1*T (Dr5100 H) +
    20*z^0*T (Dr4200 H) +
    -12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))))) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (Pr4200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideLateDrop14x0 (hi : Raw.index H≤6) (hz7 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz8 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz11 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=8316) (by decide) (by decide))
  have eq : (8316:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    (-140*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (77*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (2310*z^6) * T (iter 0 3 ((D1122 H))) +
    (-147*z^2) * (Dr6001 (T H)) +
    (45*z^5) * (Dr7000 (T H)) +
    (-462*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (1008*z^1) * (Dr5101 (T H)) +
    (-105*z^4) * (Dr6100 (T H)) +
    (-630*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-105*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (231*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-210*z^3) * (Dr5200 (T H)) +
    (315*z^1) * (Dr3400 (T H)) + z^10 * (60*z^2*T (Dr7000 H) +
    147*z^1*T (Dr6100 H) +
    105*z^0*T (Dr5200 H) +
    -84*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
set_option Elab.async false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel
open Contact.Triple.QuadCut

theorem Trace.wideLate (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤11) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1620000)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1673444)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1849776)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 8 - 4) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 3 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideLateDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz3 : ((15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).times 15).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 18)).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 8 6 1 (by decide) (μ:=μ)
      (fun i => wideLateDrop3x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop3x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop3x2 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideLateDrop4x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop4x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop4x1 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop4x2 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideLateDrop5x0 _ _ hu.le hz0 hz3 hz4 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop5x0 _ _ hu.le hz0 hz3 hz4 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop5x1 _ _ hu.le hz0 hz1 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop5x2 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30))
    have hv := τ.collectWide g hh hu hx hn 8 5 1 (by decide) (μ:=μ)
      (fun i => wideLateDrop6x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop6x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop6x2 _ _ hu.le hz0 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop6x3 _ _ hu.le hz0 hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop6x4 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 1 (by decide) (μ:=μ)
      (fun i => wideLateDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop7x2 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop7x3 _ _ hu.le hz0 hz1 hz3 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop7x4 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0)).times 90)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0)).times 40))
    have hv := τ.collectWide g hh hu hx hn 9 5 2 (by decide) (μ:=μ)
      (fun i => wideLateDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop8x3 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop8x4 _ _ hu.le hz0 hz1 hz3 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop8x5 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 10 5 1 (by decide) (μ:=μ)
      (fun i => wideLateDrop9x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop9x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop9x2 _ _ hu.le hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop9x3 _ _ hu.le hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop9x4 _ _ hu.le hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop9x5 _ _ hu.le hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop9x6 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 5 1 (by decide) (μ:=μ)
      (fun i => wideLateDrop10x0 _ _ hu.le hz9 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop10x0 _ _ hu.le hz9 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop10x2 _ _ hu.le hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop10x3 _ _ hu.le hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop10x4 _ _ hu.le hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop10x5 _ _ hu.le hz1 hz3 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop10x6 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 10 4 3 (by decide) (μ:=μ)
      (fun i => wideLateDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideLateDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop11x4 _ _ hu.le hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop11x5 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop11x6 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideLateDrop11x7 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideLateDrop12x0 _ _ hu.le hz9 hz10 hz11 (hp i).divides,fun i => wideLateDrop13x0 _ _ hu.le hz8 hz9 hz10 hz11 (hp i).divides,fun i => wideLateDrop14x0 _ _ hu.le hz7 hz8 hz11 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger


private theorem Trace.elevenPeaksFalse (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree≤11) (hd : D.natDegree ≤ 1007)
    (hL : 1441781 ≤ altitude (131071+D.natDegree) H)
    {rate : ElevenRates} {ws : List ElevenDual}
    (hc : checkTripleEleven rate (shapes 9) ws = true)
    (hq : rate.q9 = 1673444)
    (h8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < rate.q8)
    (h9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < rate.q9)
    (h10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < rate.q10)
    (p8 : Peaks 6 rate.z8 (grid ρ) (word ρ fam) μ (Fibre.lower (pd 3 (pd 3 H))))
    (p9 : Peaks 7 (rate.z8+1) (grid ρ) (word ρ fam) μ (Fibre.lower (pd 3 (pd 3 H))))
    (p10 : Peaks 8 (rate.z8+2) (grid ρ) (word ρ fam) μ (Fibre.lower (pd 3 (pd 3 H)))) :
    False := by
  obtain ⟨_,⟨M⟩⟩ := τ.fibreModel g hh hu ht (n:=9) (by decide) hb
  let a := fun i => min (μ i) 10 - 2
  have ha (i : I) : a i ≤ 8 := by dsimp [a]; omega
  have hne := fibreNe hu ht
  have hal (i : I) : a i ≤ Fibre.ord (grid ρ i) (word ρ fam i) (Fibre.lower (pd 3 (pd 3 H))) :=
    (touch_le hne (p10 i)).1
  have htop (i : I) (he : Fibre.ord (grid ρ i) (word ρ fam i) (Fibre.lower (pd 3 (pd 3 H))) = a i) :
      Fibre.top (grid ρ i) (word ρ fam i) (Fibre.lower (pd 3 (pd 3 H))) ≤ rate.z8+(a i-6) := by
    by_cases hI : a i ≤ 6
    · have he' : min (μ i) (6+2) - 2 = a i := by dsimp [a] at *; omega
      have hp := (touch_le hne (p8 i)).2 (he'.trans he.symm)
      omega
    by_cases hII : a i = 7
    · have he' : min (μ i) (7+2) - 2 = a i := by dsimp [a] at *; omega
      have hp := (touch_le hne (p9 i)).2 (he'.trans he.symm)
      omega
    · have hx := ha i
      have hp := (touch_le hne (p10 i)).2 he.symm
      omega
  have hU : altitude (131071+D.natDegree) H ≤ 1673444 := by omega
  have hres := M.elevenClaim hc hL hU (by omega) (by omega) ha hal htop
  have hA : (∑ i, (6-a i)) ≤ ∑ i, (8-μ i) :=
    sum_le_sum (fun i _ => by dsimp [a]; omega)
  have hB : (∑ i, (7-a i)) ≤ ∑ i, (9-μ i) :=
    sum_le_sum (fun i _ => by dsimp [a]; omega)
  have hC : (∑ i, (8-a i)) ≤ ∑ i, (10-μ i) :=
    sum_le_sum (fun i _ => by dsimp [a]; omega)
  rcases hres with hres|hres|hres
  · have h := hres.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hA _) _)
    omega
  · have h := hres.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hB _) _)
    omega
  · have h := hres.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hC _) _)
    omega


theorem Trace.elevenEarlyGrant (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree≤11) (hs : topSlope H≤14) (hd : D.natDegree≤1007)
    (hL : 1441781 ≤ altitude (131071+D.natDegree) H)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1541366 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1673444 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1912300 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨h8,h9,h10⟩ := he
  obtain ⟨p8,p9,p10⟩ := τ.wideEleven g hh hu hb hs hp h8 h9 (by omega)
  exact τ.elevenPeaksFalse g hh hu ht hb hd hL elevenEarlyChecked rfl h8 h9 h10
    (fibrePeaks (a:=6) (p:=1) hu (by omega) hp p8)
    (fibrePeaks (a:=7) (p:=2) hu (by omega) hp p9)
    (fibrePeaks (a:=8) (p:=3) hu (by omega) hp p10)

theorem Trace.elevenLateGrant (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree≤11) (hs : topSlope H≤14) (hd : D.natDegree≤1007)
    (hL : 1441781 ≤ altitude (131071+D.natDegree) H)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1620000 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1673444 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1849776 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨h8,h9,h10⟩ := he
  obtain ⟨p8,p9,p10⟩ := τ.wideLate g hh hu hb hs hp h8 h9 h10
  exact τ.elevenPeaksFalse g hh hu ht hb hd hL elevenLateChecked rfl h8 h9 h10
    (fibrePeaks (a:=6) (p:=2) hu (by omega) hp p8)
    (fibrePeaks (a:=7) (p:=3) hu (by omega) hp p9)
    (fibrePeaks (a:=8) (p:=4) hu (by omega) hp p10)

end Aster71.Swell
end
end
