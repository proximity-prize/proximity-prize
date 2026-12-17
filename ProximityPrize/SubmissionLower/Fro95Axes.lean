import ProximityPrize.SubmissionLower.Fro95Direction
import ProximityPrize.SubmissionLower.Fro95Rank
import ProximityPrize.SubmissionLower.Fro95Nil
import ProximityPrize.SubmissionLower.Pivot87
import ProximityPrize.SubmissionLower.Proof07Prefix

/-! Constants for the two directions inject into just one p by p
rectangle per chart monomial. Use a term of maximal degree in the
last two variables, so that the other partials cannot contribute. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6977.HigherDetect
open Koala6979.Part41 Koala6979.Part41.Pivot87
open Koala6979.Part27 Koala6979.Proof07.Prefix
open Koala6978.Jet4.Subcase2bCore
open MvPolynomial
open K1_13 (InBox Shape)
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => MvPolynomial (Fin 4) K
local notation "q" => K1.p

theorem vanished (a b:Fin 4 → K) (minor:a 0*b 1-a 1*b 0≠0)
    (f:R) (ha:dir a f=0) (hb:dir b f=0)
    (d:Exp) (h2:d+Finsupp.single 2 1 ∉ f.support)
    (h3:d+Finsupp.single 3 1 ∉ f.support) :
    (pderiv 0 f).coeff d=0 ∧ (pderiv 1 f).coeff d=0:=by
  have hide (c:Fin 4 → K) (h:dir c f=0):
      c 0*(pderiv 0 f).coeff d + c 1*(pderiv 1 f).coeff d = 0:=by
    have hh:=congrArg (fun z:R=>z.coeff d) h
    have u:(pderiv 2 f).coeff d=0:=by rw [coeff_pderiv,notMem_support_iff.mp h2,zero_mul]
    have v:(pderiv 3 f).coeff d=0:=by rw [coeff_pderiv,notMem_support_iff.mp h3,zero_mul]
    simpa [dir,Fin.sum_univ_four,coeff_smul,u,v] using hh
  have h:=hide a ha
  have h':=hide b hb
  constructor
  · apply (mul_eq_zero.mp (show (a 0*b 1-a 1*b 0)*(pderiv 0 f).coeff d=0 by
      linear_combination b 1*h-a 1*h')).resolve_left minor
  · apply (mul_eq_zero.mp (show (a 0*b 1-a 1*b 0)*(pderiv 1 f).coeff d=0 by
      linear_combination a 0*h'-b 0*h)).resolve_left minor

variable [CharP K K1.p]
theorem divisible (a b:Fin 4 → K) (minor:a 0*b 1-a 1*b 0≠0)
    (f:R) (ha:dir a f=0) (hb:dir b f=0)
    {e:Exp} (he:e∈f.support) (maxi:∀ d∈f.support,d 2+d 3≤e 2+e 3)
    (i:Fin 4) (hi:i<2): q ∣ e i:=by
  by_cases z:e i=0
  · rw [z];exact dvd_zero _
  let d:=e-Finsupp.single i 1
  have eq:d+Finsupp.single i 1=e:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have top:e 2+e 3=d 2+d 3:=by
    rw [←eq];simp [Finsupp.single_apply,show i≠2 by omega,show i≠3 by omega]
  have h:=vanished a b minor f ha hb d
    (by intro h;have r:=maxi _ h;simp [Finsupp.single_apply] at r;omega)
    (by intro h;have r:=maxi _ h;simp [Finsupp.single_apply] at r;omega)
  have hz:(pderiv i f).coeff d=0:=by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h.1
    exact h.2
  rw [coeff_pderiv,eq,← Nat.cast_succ] at hz
  have hz':= (mul_eq_zero.mp hz).resolve_left (mem_support_iff.mp he)
  rw [←eq,Finsupp.add_apply,Finsupp.single_eq_same]
  exact (CharP.cast_eq_zero_iff K q _).mp hz'

def room (r:Shape):Submodule K (MvPolynomial (Fin 4) K):=
  Box4Submodule K (q*(r.b+1)-1) (q*(r.j+1)-1) (q*(r.t+1)-1)
abbrev half : ℕ:=1065353217
abbrev Cell (r:Shape) (d:ℕ):=↥(rectangle r.b (r.j-d) r.t) × Fin half × Fin half
abbrev Slots (r:Shape):=Cell r 0 ⊕ Cell r 1 ⊕ Cell r 1 ⊕ Cell r 2
def grid (r:Shape):=(rectFast r.b r.j r.t + rectFast r.b (r.j-1) r.t +
                       rectFast r.b (r.j-1) r.t + rectFast r.b (r.j-2) r.t) * half^2

def pick {r:Shape} {d:ℕ} (a b:ℕ) (z:Cell r d):Exp:=
  Finsupp.equivFunOnFinite.symm ![q*z.1.val.2.2.2,q*z.1.val.2.2.1,
    q*z.1.val.2.1+z.2.1.val+a,q*z.1.val.1+z.2.2.val+b]
def locate {r:Shape} : Slots r → Exp
  | .inl z => pick 0 0 z
  | .inr (.inl z) => pick half 0 z
  | .inr (.inr (.inl z)) => pick 0 half z
  | .inr (.inr (.inr z)) => pick half half z

theorem closed (r:Shape) (e:Exp) (h0:q ∣ e 0) (h1:q ∣ e 1)
    (hb:bw e ≤ q*(r.b+1)-1) (hj:jw e ≤ q*(r.j+1)-1) (ht:e 3≤q*(r.t+1)-1):
    ∃ z:Slots r,locate z=e:=by
  unfold bw at hb
  unfold jw at hj
  change e 0+e 1+e 2+e 3 ≤ 2130706433*(r.b+1)-1 at hb
  change e 1+2*e 2+3*e 3 ≤ 2130706433*(r.j+1)-1 at hj
  change e 3≤2130706433*(r.t+1)-1 at ht
  have aux (a b d:ℕ) (hd:2130706433*d≤2*a+3*b) (ha:a≤e 2%2130706433)
      (hb':b≤e 3%2130706433) (ha':e 2%2130706433<a+1065353217)
      (hc:e 3%2130706433<b+1065353217) :
      ∃ z:Cell r d,pick a b z=e:=by
    have mem:(⟨e 3/q,e 2/q,e 1/q,e 0/q⟩:Quad)∈rectangle r.b (r.j-d) r.t:=by
      rw [rectangle_mem]
      change e 0/2130706433+e 1/2130706433+e 2/2130706433+e 3/2130706433≤_ ∧
        e 1/2130706433+2*(e 2/2130706433)+3*(e 3/2130706433)≤_ ∧
        e 3/2130706433≤_
      omega
    refine ⟨(⟨_,mem⟩,⟨e 2%q-a,show e 2%2130706433-a<1065353217 by omega⟩,
      ⟨e 3%q-b,show e 3%2130706433-b<1065353217 by omega⟩),?_⟩
    ext i
    fin_cases i <;> simp [pick,Nat.mul_div_cancel' h0,Nat.mul_div_cancel' h1,
      Nat.add_assoc,Nat.sub_add_cancel (show a≤e 2%q from ha),
      Nat.sub_add_cancel (show b≤e 3%q from hb'),Nat.div_add_mod]
  by_cases a:e 2%2130706433<1065353217 <;> by_cases b:e 3%2130706433<1065353217
  · obtain ⟨z,hz⟩:=aux 0 0 0 (by decide)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨.inl z,hz⟩
  · obtain ⟨z,hz⟩:=aux 0 1065353217 1 (by decide)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨.inr (.inr (.inl z)),hz⟩
  · obtain ⟨z,hz⟩:=aux 1065353217 0 1 (by decide)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨.inr (.inl z),hz⟩
  · obtain ⟨z,hz⟩:=aux 1065353217 1065353217 2 (by decide)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨.inr (.inr (.inr z)),hz⟩

theorem axisRank (a b:Fin 4 → K) (minor:a 0*b 1-a 1*b 0≠0)
    (r:Shape) (V:Submodule K (MvPolynomial (Fin 4) K)) (hv:V≤room r)
    (ha:∀ f∈V,dir a f=0) (hb:∀ f∈V,dir b f=0):
    Module.finrank K V ≤ grid r:=by
  classical
  let L : V →ₗ[K] (Slots r → K):={
    toFun f z:=f.val.coeff (locate z)
    map_add' f g:=by ext z;simp
    map_smul' c f:=by ext z;simp}
  have inj:Function.Injective L:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f he
    apply Subtype.ext
    by_contra hn
    obtain ⟨e,hm,maxi⟩:=Finset.exists_max_image f.val.support (fun d=>d 2+d 3)
      (support_nonempty.mpr hn)
    have h:=divisible a b minor f.val (ha _ f.property) (hb _ f.property) hm maxi
    have hc:=mem_box4Submodule_iff.mp (hv f.property)
    obtain ⟨d,j,t⟩:=held (x:=⟨q*(r.b+1)-1,q*(r.j+1)-1,q*(r.t+1)-1⟩) hm hc
    obtain ⟨z,hz⟩:=closed r e (h 0 (by decide)) (h 1 (by decide)) d j t
    have hl:f.val.coeff (locate z)=0:=congrFun he z
    rw [hz] at hl
    exact mem_support_iff.mp hm hl
  have hh:=LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi,Slots,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,rect_eq,grid,sq,Nat.sub_zero] at hh ⊢
  exact hh.trans_eq (by ring)

theorem dir_room (r:Shape) (a:Fin 4 → K) (f:R) (hf:f∈room r):
    dir a f∈room r:=by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have h:=mem_box4Submodule_iff.mp hf
  apply mem_box4Submodule_iff.mpr
  rw [shape4_b_eq,shape4_t_eq] at h ⊢
  exact ⟨(weightedTotalDegree_pderiv_le_sub _ _ _).trans (tsub_le_self.trans h.1),
    (weightedTotalDegree_pderiv_le_sub _ _ _).trans (tsub_le_self.trans h.2.1),
    (weightedTotalDegree_pderiv_le_sub _ _ _).trans (tsub_le_self.trans h.2.2)⟩

theorem sectorRoom (r:Shape) (a b:Fin 4 → K) (minor:a 0*b 1-a 1*b 0≠0):
    Sector (room r) (direction a) (direction b) (grid r) q:=
  ⟨dir_comm a b,dir_room r a,dir_room r b,dir_nil q (by decide) a,dir_nil q (by decide) b,
    fun V _ h=>axisRank a b minor r V h⟩

end
end Fro95
