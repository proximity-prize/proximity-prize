import ProximityPrize.SubmissionLower.Tail99Rank
import ProximityPrize.SubmissionLower.Occupy85

/-! A rank refinement when the large quotient contains no small vectors
outside the divisor ideal. Use the full legal support for the sum space,
and charge the intersection after cancelling one additional factor. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

namespace Koala6979.Proof08
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Row4Bank24000
open K1_13_2_2 (gradeWeight oldWeight)
open Proof07.Prefix (rectFast)
variable {F:Type} [Field F] {U:Rows F} {f:Jets F} {i k:ℕ}

private theorem fits108 {g:Jets F} {b j t:ℕ} (h:g∈Box4Submodule F b j t):
    Part27.Fits b j t g:=by
  intro m hm
  obtain ⟨hb,hj,ht⟩:=mem_box4Submodule_iff.mp h
  have h₁:m.sum (fun _ k => k) ≤ (shape4 g).b:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at h₁
  have h₂:m.weight Fin.val ≤ (shape4 g).j:=MvPolynomial.le_weightedTotalDegree _ hm
  have h₃:m 3 ≤ (shape4 g).t:=by
    change _ ≤ g.degreeOf 3
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f:=fun a:Part27.Exp4=>a 3) hm
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul,Nat.mul_comm] at h₂
  omega

private theorem product108 (hf:f ≠ 0) (hb:(shape4 f).b=22) (hj:(shape4 f).j=11)
    (ht:1≤(shape4 f).t) (ht':(shape4 f).t≤3) (ha:i≤399)
    {g:Jets F} (hg:g∈Box4Submodule F 20000 9500 3120) :
    (f^i*g).support⊆jetColumns24000:=by
  intro m hm
  have gn:g≠0:=by
    intro he
    rw [he,mul_zero,support_zero] at hm
    exact notMem_empty _ hm
  have bc:f^i*g∈Box4Submodule F 28799 13920 4320:=by
    rw [mem_box4Submodule_iff]
    obtain ⟨b,j,t⟩:=mem_box4Submodule_iff.mp hg
    have hc:=shape4_mul_eq (pow_ne_zero i hf) gn
    have hp : shape4 (f^i) = (shape4 f).scale i:=Part42.caps_pow hf i
    rw [hp] at hc
    have h₁:=Nat.mul_le_mul_left i ht'
    simp only [Shape.scale,hb,hj] at hc
    omega
  obtain ⟨b,j,t⟩:=fits108 bc m hm
  apply jetExponents24000_finite.mem_toFinset.mpr
  change m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
    m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight)
  have he:m.weight gradeWeight = m 0 + m 1 + m 2 + m 3:=by
    simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,gradeWeight]
  rw [he,cap24000,ite_eq_left (by omega)]
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,oldWeight,smul_eq_mul,Nat.mul_comm]
  omega

def loss108:ℕ:=rectFast 20000 9500 3120 - rectFast 19978 9489 3119

theorem occupy108 (hu:Source U) (hf:f ≠ 0) (hd:∀ W∈U k, f^i∣W)
    (hs:∀ W∈U k,W.support⊆jetColumns24000)
    (hb:(shape4 f).b=22) (hj:(shape4 f).j=11)
    (ht:1≤(shape4 f).t) (ht':(shape4 f).t≤3) (ha:i≤399)
    (small:∀ g, f^i*g∈U k → (shape4 g).b≤20000 → (shape4 g).j≤9500 → f∣g) :
    Module.finrank F (U k) ≤
      rectFast (32160-i*22) (13920-i*11) (4320-i) - Tail99.gone (13920-i*11) - loss108:=by
  let V:=quotientSubmodule (U k) (f^i)
  let B:=Box4Submodule F 20000 9500 3120
  let A:=Box4Submodule F (32160-i*22) (13920-i*11) (4320-i)
  have hp : shape4 (f^i) = (shape4 f).scale i:=Part42.caps_pow hf i
  have src: U k ≤ Box4Submodule F 32160 13920 4320:=by
    intro g hg
    exact mem_box4Submodule_iff.mpr (hu.box k g hg)
  have va:V ≤ A:=by
    intro g hg
    have hh:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub src (pow_ne_zero i hf) hg)
    apply mem_box4Submodule_iff.mpr
    rw [hp] at hh
    simp only [Shape.scale,hb,hj] at hh
    have :=Nat.mul_le_mul_left i ht
    omega
  have ba:B ≤ A:=by
    intro g hg
    have hh:=mem_box4Submodule_iff.mp hg
    apply mem_box4Submodule_iff.mpr
    omega
  have ab:=Part41.box_info85 F (32160-i*22) (13920-i*11) (4320-i)
  rw [max_eq_left (by omega:13920-i*11≤32160-i*22)] at ab
  haveI : Module.Finite F A:=ab.1
  haveI : Module.Finite F V:=Submodule.finiteDimensional_of_le va
  haveI : Module.Finite F B:=Submodule.finiteDimensional_of_le ba
  have incline:∀ q∈V⊔B,(f^i*q).support⊆jetColumns24000:=by
    intro q hq
    obtain ⟨g,hg,r,hr,rfl⟩:=Submodule.mem_sup.mp hq
    rw [mul_add]
    exact (support_add ..).trans (Finset.union_subset (hs _ hg) (product108 hf hb hj ht ht' ha hr))
  have p:i*22≤(f^i).totalDegree:=by
    change i*22≤(shape4 (f^i)).b
    rw [hp]
    simp [Shape.scale,hb]
  have vmax:=Tail99.project_rank (V⊔B) (i*22) (13920-i*11) (4320-i) (pow_ne_zero _ hf) p
    (fun _ h => fits108 (show _∈A from (sup_le va ba) h)) incline (by omega) (by omega) (by omega)
  have vmin:Module.finrank F ↥(V⊓B) ≤ rectFast 19978 9489 3119:=by
    have hdv:∀ q∈V⊓B,f∣q:=by
      intro q hq
      obtain ⟨hv,he⟩:=Submodule.mem_inf.mp hq
      obtain ⟨be,je,_⟩:=mem_box4Submodule_iff.mp he
      exact small _ hv be je
    rw [← finrank_quotientSubmodule _ hf hdv,← (Part41.box_info85 F 19978 9489 3119).2]
    haveI : Module.Finite F (Box4Submodule F (max 19978 9489) 9489 3119):=
      (Part41.box_info85 F 19978 9489 3119).1
    apply Submodule.finrank_mono
    intro q hq
    have hh:=mem_box4Submodule_iff.mp
      (quotientSubmodule_le_box4_sub (show V⊓B≤Box4Submodule F 20000 9500 3120 from inf_le_right) hf hq)
    apply mem_box4Submodule_iff.mpr
    omega
  have sum:=Submodule.finrank_sup_add_finrank_inf_eq V B
  have vd:Module.finrank F V=Module.finrank F (U k):=finrank_quotientSubmodule _ (pow_ne_zero _ hf) hd
  have bd:Module.finrank F B=rectFast 20000 9500 3120:=(Part41.box_info85 F 20000 9500 3120).2
  have glue:∀d e a b m n r s:ℕ, d≤m-n → e≤s → d+e=a+b → b=r → s≤r → a≤m-n-(r-s) := by
    intros
    omega
  rw [vd,bd] at sum
  exact glue _ _ _ _ _ _ _ _ vmax vmin sum rfl (by decide +kernel)

end
end Koala6979.Proof08
