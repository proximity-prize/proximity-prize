import ProximityPrize.SubmissionLower.Tail95Fees
import ProximityPrize.SubmissionLower.Occup108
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

def dim108 (b j i:ℕ) : ℕ :=
  if 32160 < i*b ∨ 13920 < i*j ∨ 4320 < i then 0 else
    let x:=32160-i*b
    let y:=13920-i*j
    let z:=4320-i
    let h:=if i*b+y≤28800 ∧ y≤2*z+8000 then Tail99.gone y else 0
    min supportSize (min (simplexFast x) (rectFast x y z - h))

theorem exact108 (hu:Source U) (hf:f ≠ 0) (hd:∀ W∈U k, f^i∣W)
    (hs:∀ W∈U k,W.support⊆jetColumns24000)
    (hb:b ≤ (shape4 f).b) (hj:j ≤ (shape4 f).j) (ht:1 ≤ (shape4 f).t) :
    Module.finrank F (U k) ≤ dim108 b j i:=by
  let V:=(U k).comap (LinearMap.mulLeft F (f^i))
  have cap:∀ g∈V,g≠0 → i*b+(shape4 g).b ≤ 32160 ∧
      i*j+(shape4 g).j ≤ 13920 ∧ i+(shape4 g).t ≤ 4320:=by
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
  unfold dim108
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
  obtain ⟨fin,eq⟩:=Part41.box_info85 F (32160-i*b) (13920-i*j) (4320-i)
  rw [←eq]
  apply Submodule.finrank_mono
  intro g hg
  by_cases hn:g=0
  · rw [hn]; exact Submodule.zero_mem _
  apply mem_box4Submodule_iff.mpr
  have := cap g hg hn
  omega

def band108 (k:ℕ) : ℕ :=
  let a:=Tail95.force 22 11 k
  if 1≤a ∧ a≤399 ∧ k-3-a=2 then
    rectFast (32160-a*22) (13920-a*11) (4320-a) - Tail99.gone (13920-a*11) - loss108
  else dim108 22 11 a

def total108 (n:ℕ):ℕ:=Nat.rec (motive:=fun _ => ℕ) 0 (fun i s=>s+band108 (i+1)) n
theorem total108_eq (n:ℕ):total108 n=∑ i∈range n,band108 (i+1):=by
  induction n with
  | zero=>simp [total108]
  | succ n ih=>rw [sum_range_succ,←ih];rfl

theorem upper108 : total108 1560 < 515300000000000000 := by decide +kernel

theorem block108b (hu:Source U) (supply:∃ t,515300000000000000 ≤ Part41.prefixMass (fun i=>Module.finrank F (U i)) t)
    (hf:f ≠ 0) (hs:∀ i,∀ W∈U i,W.support⊆jetColumns24000)
    (hb:(shape4 f).b=22) (hj:(shape4 f).j=11)
    (ht:1≤(shape4 f).t) (ht':(shape4 f).t≤3)
    (hd:∀ i,∀ W∈U i,f^(Tail95.force 22 11 i)∣W)
    (small:∀ i a, i-3-a=2 → ∀ g, f^a*g∈U i → (shape4 g).b≤20000 → (shape4 g).j≤9500 → f∣g) :
    False:=by
  obtain ⟨m,hm⟩:=supply
  apply upper108.not_ge
  rw [total108_eq]
  have eq:(∑ i∈range 1560,band108 (i+1))=∑ i∈range (max 1560 m),band108 (i+1):=by
    apply sum_subset (range_mono (le_max_left _ _))
    intro i _ hi
    have hh:=Tail95.obsolete (b:=22) (j:=11) (by unfold Tail95.Hot;omega)
      (k:=i+1) (by simp only [mem_range] at hi;omega)
    unfold band108
    dsimp only
    rw [if_neg (by omega)]
    unfold dim108
    rw [if_pos (by omega)]
  rw [eq]
  refine hm.trans ?_
  unfold Part41.prefixMass
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (le_max_right 1560 m)))
  refine sum_le_sum fun u _ => ?_
  unfold band108
  dsimp only
  split
  · rename_i h
    exact occupy108 hu hf (hd (u+1)) (hs _) hb hj ht ht' h.2.1 (small _ _ h.2.2)
  exact exact108 hu hf (hd (u+1)) (hs _) hb.ge hj.ge ht

end
end Koala6979.Proof08
