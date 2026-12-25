import ProximityPrize.SubmissionBinaryLower.JExpand65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem shape {a:F[X]} (ha:a.natDegree≤3) (b:F[X]):
    ∃ m n:ℕ,n≤3 ∧ (a*b^128).natDegree=n+128*m:=by
 by_cases hz:a*b^128=0
 ·exact ⟨0,0,by decide, by simp [hz]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp hz
 exact ⟨b.natDegree,a.natDegree,ha,by rw[natDegree_mul ax bx,natDegree_pow]⟩

theorem reject65 (η:BF64 →+* F) {a b c d f g:F[X]}
 (ha:a.natDegree≤3) (hb:b.natDegree≤3) (hc:c.natDegree≤3)
 (hd:d.natDegree≤3) (hf:f.natDegree≤3) (hg:g.natDegree≤4) (nz:a≠0∨b≠0)
 (eq:obstruction a b c d f g (linear η top52) (linear η base52) (linear η low5)): False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne
 obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have cap:∀ p∈S,p.natDegree≤w.natDegree:=by
  intro p h
  by_cases z:p=0
  ·simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only [S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n≤3 ∧ w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  ·exact shape ha _
  ·exact shape ha _
  ·exact shape hb _
  ·exact shape hb _
  ·exact shape hb _
 rw[en] at cap
 have row := fun i (hi:Digit i) => read65 ha hb hc hd hf hg (sparse_linear η top52)
  (sparse_linear η base52) (sparse_linear η low5) eq m n i cn hi
  (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S]))
 obtain ⟨p00,p01,p02,p03,p04⟩:=tile0 η
 obtain ⟨p10,p11,p12,p13,p14⟩:=tile1 η
 obtain ⟨p20,p21,p22,p23,p24⟩:=tile2 η
 obtain ⟨p30,p31,p32,p33,p34⟩:=tile3 η
 obtain ⟨p40,p41,p42,p43,p44⟩:=tile4 η
 have q0:=row 112 (by unfold Digit;decide)
 rw[p00,p10,p20,p30,p40] at q0
 have q1:=row 104 (by unfold Digit;decide)
 rw[p01,p11,p21,p31,p41] at q1
 have q2:=row 88 (by unfold Digit;decide)
 rw[p02,p12,p22,p32,p42] at q2
 have q3:=row 100 (by unfold Digit;decide)
 rw[p03,p13,p23,p33,p43] at q3
 have q4:=row 84 (by unfold Digit;decide)
 rw[p04,p14,p24,p34,p44] at q4
 obtain ⟨z0,z1,z2,z3,z4⟩:=separate65 η _ _ _ _ _ q0 q1 q2 q3 q4
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
 ·exact z0
 ·exact z1
 ·exact z2
 ·exact z3
 ·exact z4
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
