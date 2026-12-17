import ProximityPrize.SubmissionLower.Tail99Rank
import ProximityPrize.SubmissionLower.Occupy85
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

namespace Koala6979.Proof08
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Part28 (mass supportSize)
open Proof07.Prefix (simplexFast choose_eq rectFast)
variable {F:Type} [Field F] {U:Rows F} {f:Jets F} {b j t i k:ℕ}

def dim99 (b j i:ℕ) : ℕ :=
  if 32160 < i*b ∨ 13920 < i*j ∨ 4320 < i*4 then 0 else
    let x:=32160-i*b
    let y:=13920-i*j
    let z:=4320-i*4
    let h:=if i*b+y≤28800 ∧ y≤2*z+8000 then Tail99.gone y else 0
    min supportSize (min (simplexFast x) (rectFast x y z - h))

theorem exact99 (hu:Source U) (hf:f ≠ 0) (hd:∀ W∈U k, f^i∣W)
    (hs:∀ W∈U k,W.support⊆jetColumns24000)
    (hb:b ≤ (shape4 f).b) (hj:j ≤ (shape4 f).j) (ht:4 ≤ (shape4 f).t) :
    Module.finrank F (U k) ≤ dim99 b j i:=by
  let V:=(U k).comap (LinearMap.mulLeft F (f^i))
  have cap:∀ g∈V,g≠0 → i*b+(shape4 g).b ≤ 32160 ∧
      i*j+(shape4 g).j ≤ 13920 ∧ i*4+(shape4 g).t ≤ 4320:=by
    intro g hg hn
    have h:InBox (Part42.caps (f^i*g)) Part41.bank:=hu.box k (f^i*g) hg
    rw [Part42.caps_mul (pow_ne_zero _ hf) hn,Part42.caps_pow hf] at h
    change InBox (((shape4 f).scale i).plus (shape4 g)) Part41.bank at h
    simp only [InBox,K1_13.Shape.plus,K1_13.Shape.scale,Part41.bank] at h
    have hb':=Nat.mul_le_mul_left i hb
    have hj':=Nat.mul_le_mul_left i hj
    have ht':=Nat.mul_le_mul_left i ht
    omega
  have hr:Module.finrank F V = Module.finrank F (U k):=by
    let L:=LinearMap.mulLeft F (f^i)
    let M:V →ₗ[F] U k:=(L.domRestrict V).codRestrict (U k) (fun q => q.property)
    have hinj:Function.Injective M:=by
      intro g h eq
      have hm:f^i*g.val = f^i*h.val:=congrArg Subtype.val eq
      exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero i hf) hm)
    have hsur:Function.Surjective M:=by
      rintro ⟨g,hg⟩
      obtain ⟨q,hq⟩:=hd _ hg
      exact ⟨⟨q,by change f^i*q∈U k;rwa [←hq]⟩,Subtype.ext hq.symm⟩
    exact (LinearEquiv.ofBijective M ⟨hinj,hsur⟩).finrank_eq
  rw [←hr]
  unfold dim99
  split
  · have h:V=⊥:=by
      apply eq_bot_iff.mpr
      intro g hg
      rw [Submodule.mem_bot]
      by_contra hn
      have:=cap g hg hn
      omega
    rw [h];simp
  refine le_min (hr.le.trans (hu.size _)) (le_min ?_ ?_)
  · rw [← choose_eq]
    apply Part28.simplex_dim
    intro g hg m hm
    have hi:=cap g hg (MvPolynomial.support_nonempty.mp ⟨m,hm⟩)
    have hh:m.sum (fun _ k => k) ≤ (shape4 g).b:=MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at hh
    omega
  split
  · rename_i h
    have hh:i*b≤(f^i).totalDegree:=by
      change i*b≤(Part42.caps (f^i)).b
      rw [Part42.caps_pow hf]
      exact Nat.mul_le_mul_left i hb
    refine Tail99.project_rank _ _ _ _ (pow_ne_zero i hf) hh ?_ (fun _ hg=>hs _ hg) h.1 (by omega) h.2
    intro g hg m hm
    have hi:=cap g hg (MvPolynomial.support_nonempty.mp ⟨m,hm⟩)
    have h₁:m.sum (fun _ k => k) ≤ (shape4 g).b:=MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at h₁
    have h₂:m.weight Fin.val ≤ (shape4 g).j:=MvPolynomial.le_weightedTotalDegree _ hm
    have h₃:m 3 ≤ (shape4 g).t:=by
      change _ ≤ g.degreeOf 3
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f:=fun a:Part27.Exp4=>a 3) hm
    simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul,Nat.mul_comm] at h₂
    omega
  rw [Nat.sub_zero]
  obtain ⟨fin,eq⟩:=Part41.box_info85 F (32160-i*b) (13920-i*j) (4320-i*4)
  rw [←eq]
  apply Submodule.finrank_mono
  intro g hg
  by_cases hn:g=0
  · rw [hn]; exact Submodule.zero_mem _
  apply mem_box4Submodule_iff.mpr
  have := cap g hg hn
  omega
end
end Koala6979.Proof08

