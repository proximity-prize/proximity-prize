import ProximityPrize.SubmissionBinaryLower.FourthJetAdd49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B:ℕ} {n:ℕ} (a:Core g n) (cap:n≤4)
    (prec:¬OrdinaryOrder (corrected g.f g.h) (n+1+1))
include a cap prec in
theorem slope_poly:
    ∃q:L[X],q≠0∧q.natDegree≤5 ∧
      ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
  have t:OrdinaryOrder (corrected g.f g.h) (n+1):=by
    intro i j ij
    rw [corrected,coeff_add,coeff_C_mul,coeff_add]
    have w:(X*(g.f.coeff j)).coeff i=0:=by
      cases i with
      | zero=> simp
      | succ i=>rw [coeff_X_mul];exact a.pf i j (by omega)
    rw [w,zero_add]
    cases j with
    | zero=>simp
    | succ j=>rw [coeff_X_mul];exact a.ph i j (by omega)
  obtain ⟨w,h⟩:=blow_divisible _ _ t
  have nz:=reduced_nonzero_of_exact _ _ _ t prec h
  exact ⟨_,nz,(reduced_degree_le _ _ _ h).trans (by omega),fun s v=>slope_order s v (a.first s v) h⟩

def twig (U:Finset L):Deck L:=⟨U.image (fun z=>[0,z]),fun _=>9425,by
    intro k hk
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
    simp,fun _ _=>by decide⟩

theorem twig_eq (P:L[X]) (U:Finset L):
    (twig U).reward P=(if P.eval 0=0∧P.coeff 1∈U then 9425 else 0) ∧
    (twig U).count P=(if P.eval 0=0∧P.coeff 1∈U then 1 else 0):=by
  have H (z:L):keyMatches [0,z] P↔P.eval 0=0∧P.coeff 1=z:=by
    rw [matches_cons]
    simp only [keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
    simp [eq_comm]
  have F:(twig U).keys.filter (fun k=>keyMatches k P)=if P.eval 0=0∧P.coeff 1∈U then
    {[0,P.coeff 1]} else ∅:=by
    ext k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk,matchk⟩
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
      obtain ⟨eq,rfl⟩:=(H _).mp matchk
      rw [ite_eq_left ⟨eq,hz⟩]
      exact Finset.mem_singleton_self _
    · split_ifs with h
      · intro hk
        obtain rfl:=Finset.mem_singleton.mp hk
        exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
      simp
  rw [Deck.reward,Deck.count,←Finset.sum_filter,F,←Finset.sum_filter,F]
  split_ifs <;> simp [twig]

theorem twig_cost (d:Deck L) (U:Finset L) (w:L→ℕ)
    (e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=9425*w z)
    (b:(∑z∈U,(w z+1))≤5):
    (d.overlay (twig U)).cost≤ d.cost+9425^2*9:=by
  have inj:Function.Injective (fun z:L=>[0,z]):=by simp [Function.Injective]
  have first:(twig U).cost=U.card*9425^2:=by
    simp only [Deck.cost,twig]
    rw [Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul]
  have cross:(∑k∈(twig U).keys,if k∈d.keys then d.wt k*(twig U).wt k else 0)=
    9425^2*∑z∈U,w z:=by
    rw [twig,Finset.sum_image inj.injOn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have h:=e z hz
    change (if [0,z]∈d.keys then d.wt [0,z]*9425 else 0)=_
    split_ifs at * <;> omega
  rw [Deck.overlay_cost,first,cross]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
  by_cases z:U=∅
  · simp [z]
  have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  omega

variable (p:Forest g B)
include a cap prec in
theorem slope_add (d:Deck L) (same:∀z:L,[0,z]∈d.keys→
    [0,z]∈p.deck.keys∧d.wt [0,z]=p.deck.wt [0,z]):
    ∃U:Finset L,(∀s:g.Sect B,s.P.eval 0=0→ s.P.coeff 1∈U) ∧
      (d.overlay (twig U)).cost≤ d.cost+9425^2*9:=by
  obtain ⟨q,qn,hq,h⟩:=slope_poly (B:=B) a cap prec
  let U:=q.roots.toFinset
  let w:L→ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
  have dvd (z:L) (v:z∈U):(X-C z)^(w z+1)∣q:=by
    unfold w
    split_ifs with j
    · obtain ⟨l,s,hs,k⟩:=p.mem (same z j).1
      have u:l=1:=by simpa using congrArg List.length k
      subst l
      rw [←k,p.units_eval _ _ hs]
      have m:s.P.eval 0=0∧s.P.coeff 1=z:=by
        simpa [Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
      rw [←m.2]
      exact h s m.1
    rw [zero_add,pow_one,dvd_iff_isRoot]
    exact (mem_roots qn).mp (Multiset.mem_toFinset.mp v)
  have pd:(∏z∈U,(X-C z)^(w z+1))∣q:=by
    apply Finset.prod_dvd_of_coprime _ dvd
    intro i _ j _ ne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
  have cap:=(natDegree_le_of_dvd pd qn).trans hq
  rw [natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at cap
  refine ⟨U,?_,twig_cost d U w ?_ cap⟩
  · intro s e
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots qn,←dvd_iff_isRoot]
    exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
  intro z _
  unfold w
  split_ifs with v
  · rw [(same z v).2];rfl
  simp
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
