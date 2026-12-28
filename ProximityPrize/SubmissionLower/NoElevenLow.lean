import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.QFinal
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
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



open Bevel Contact.Triple.QuadCut


theorem noElevenLow (hu : Raw.index H=6) (hs : topSlope H≤12)
    (hz : fourth H=0) (hf : (pd 3 (pd 3 H)).totalDegree=8) : False := by
  let W : Form k :=
    24 * pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
    32 * pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
    24 * pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
    288 * pd 0 (pd 1 (pd 2 (pd 3 (H))))
  have hw : W ∈ box k 5 0 0 := by
    have hd' (a b c d : Coord) (ht : 7≤Bevel.slope a+Bevel.slope b+Bevel.slope c+Bevel.slope d) :
        (pd a (pd b (pd c (pd d H)))).totalDegree≤5 := by
      apply le_trans (slope_range _).1
      have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
      have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
      have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
      have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
      unfold topSlope at hs ⊢
      omega
    have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 7≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) :
        pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
      have ht := index_lo i (index_lo j (index_lo q (index_lo o hu.le)))
      exact full_box.mpr ⟨hd' _ _ _ _ hv.2,by omega⟩
    unfold W
    have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 7≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) (t : ℕ) :
        (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
      induction t with
      | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
      | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q o hv)
    exact
      (Submodule.add_mem _
      (Submodule.add_mem _
      (Submodule.add_mem _
      (by simpa only [Nat.cast_ofNat] using step 1 1 2 2 (by decide) 24)
      (by simpa only [Nat.cast_ofNat] using step 0 2 2 2 (by decide) 32))
      (by simpa only [Nat.cast_ofNat] using step 1 1 1 3 (by decide) 24))
      (by simpa only [Nat.cast_ofNat] using step 0 1 2 3 (by decide) 288))
  let F := pd 3 (pd 3 H)
  have hi : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hn : F ≠ 0 := by intro he;change F.totalDegree=8 at hf;rw [he,totalDegree_zero] at hf;omega
  obtain ⟨x,hx,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => y.degree)
  have hd : x.degree=8 := he.symm.trans hf
  have h0 : ord x ≤ 0 := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at h0
  rw [deg_eq] at hd
  have eq : x=Finsupp.single 0 8 := by
    ext j
    fin_cases j <;> norm_num [Finsupp.single_apply] <;> omega
  rw [eq,MvPolynomial.mem_support_iff] at hx
  let y : Shape := Finsupp.single 0 6
  have hy : W.coeff y=0 := by
    by_contra hm
    have hp := (le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)).trans (full_box.mp hw).1
    simp [y] at hp
  change W+216*pd 0 (pd 0 F)=0 at hz
  have hp := congrArg (fun p : Form k => p.coeff y) hz
  have hv (n : ℕ) (h : 0<n ∧ n≤216) : (n:Polynomial k)≠0 :=
    (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 n).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 (by omega))
  have h216 : (216:Polynomial k) ≠ 0 := by exact_mod_cast hv 216 (by decide)
  have h8 : (8:Polynomial k) ≠ 0 := by exact_mod_cast hv 8 (by decide)
  have h7 : (7:Polynomial k) ≠ 0 := by exact_mod_cast hv 7 (by decide)
  change W.coeff y+(216*pd 0 (pd 0 F)).coeff y=0 at hp
  rw [hy,zero_add] at hp
  rw [show (216:Form k)=C 216 by rw [map_ofNat],coeff_C_mul,coeff_pderiv,coeff_pderiv] at hp
  norm_num [y,← Finsupp.single_add] at hp
  rcases hp with he|((he|he)|he)
  · exact h216 he
  · exact hx he
  · exact h8 he
  · exact h7 he
end Aster71.Swell
end
end SpotBalance
