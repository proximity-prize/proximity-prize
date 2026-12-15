import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Port79_28

/-! Full-rank alternatives for a factor shared by one order layer.
A quotient that meets the inner cap can be multiplied back by the
prescribed factor. Its absence removes the entire inner rank, even
though the original order layer only occupied part of the outer box. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}

def outer85 (x:Shape) (d:ℕ) : ℕ :=
  if 32160 < d*x.b ∨ 13920 < d*x.j ∨ 4320 < d*x.t then 0 else
    rectFast (32160-d*x.b) (13920-d*x.j) (4320-d*x.t)

def inner85 (x:Shape) (d:ℕ) (cut:Shape) : ℕ :=
  if cut.b < d*x.b ∨ cut.j < d*x.j ∨ cut.t < d*x.t then 0 else
    rectFast (cut.b-d*x.b) (min (cut.b-d*x.b) (cut.j-d*x.j)) (cut.t-d*x.t)

def cap85 (x:Shape) (d:ℕ) (cut:Shape) : ℕ := outer85 x d - inner85 x d cut

private def mono85 (a:Part27.Quad): Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a.2.2.2,a.2.2.1,a.2.1,a.1]

private theorem inj85:Function.Injective mono85:=by
  rintro ⟨d,c,b,a⟩ ⟨d',c',b',a'⟩ h
  have ha:= DFunLike.congr_fun h 0
  have hb:= DFunLike.congr_fun h 1
  have hc:= DFunLike.congr_fun h 2
  have hd:= DFunLike.congr_fun h 3
  unfold mono85 at ha hb hc hd
  simp at ha hb hc hd
  rw [ha,hb,hc,hd]

private theorem box_eq85 (x y z:ℕ) :
    Box4Submodule F (max x y) y z = restrictSupport F
      (((Part27.rectangle x y z).image mono85):Set (Fin 4 →₀ ℕ)):=by
  have he:Box4Support (max x y) y z =
      (((Part27.rectangle x y z).image mono85):Set (Fin 4 →₀ ℕ)):=by
    ext m
    let r:Part27.Quad:= ⟨m 3,m 2,m 1,m 0⟩
    have hr:mono85 r = m:=by
      ext i
      fin_cases i <;> simp [mono85,r]
    have hm : m ∈ Box4Support (max x y) y z ↔ r ∈ Part27.rectangle x y z:=by
      rw [show r=⟨m 3,m 2,m 1,m 0⟩ by rfl,Part27.rectangle_mem]
      simp only [Box4Support,Set.mem_ofPred_eq]
      rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp)]
      simp [Fin.sum_univ_four]
    rw [hm,Finset.mem_coe,Finset.mem_image]
    constructor
    · exact fun h => ⟨r,h,hr⟩
    · rintro ⟨r',h,e⟩
      exact (inj85 (e.trans hr.symm)) ▸ h
  rw [Box4Submodule,he]

private theorem box_info85 (F:Type*) [Field F] (x y z:ℕ) :
    Module.Finite F (Box4Submodule F (max x y) y z) ∧
    Module.finrank F (Box4Submodule F (max x y) y z) = rectFast x y z:=by
  rw [box_eq85]
  constructor
  · exact restrictSupport_finite (Finset.finite_toSet _)
  · rw [finrank_restrictSupport_finset,Finset.card_image_of_injective _ inj85,rect_eq]

private theorem powered85 {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

theorem occupancy85 (hb:BankColumns J) (k d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈layer D J k, f^d ∣ W) (cut:Shape)
    (none:∀ W∈layer D J k, InBox (shape4 W) cut → W=0) (cb:InBox cut bank) :
    ranks D J k ≤ cap85 (shape4 f) d cut:=by
  by_cases hz:layer D J k=⊥
  · rw [ranks,hz,finrank_bot]
    exact Nat.zero_le _
  have hn: ∃ W ∈ layer D J k,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  have ha:=pow_ne_zero d hf
  have hx:=powered85 hf d
  have hbox : ¬ (32160 < d*(shape4 f).b ∨ 13920 < d*(shape4 f).j ∨
      4320 < d*(shape4 f).t):=by
    obtain ⟨W,hw,hw0⟩:=hn
    obtain ⟨R,he⟩:=hd W hw
    have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
    have h:=mem_box4Submodule_iff.mp (layer_box D hb k hw)
    have hsum:=shape4_mul_eq ha hr
    rw [← he] at hsum
    omega
  let V:=quotientSubmodule (layer D J k) (f^d)
  let x:=32160-d*(shape4 f).b
  let y:=13920-d*(shape4 f).j
  let z:=4320-d*(shape4 f).t
  let B:=Box4Submodule F (max x y) y z
  have hVB:V ≤ B:=by
    intro g hg
    have h:=mem_box4Submodule_iff.mp
      (quotientSubmodule_le_box4_sub (layer_box D hb k) ha hg)
    apply mem_box4Submodule_iff.mpr
    unfold x y z
    omega
  obtain ⟨hB,hB'⟩:=box_info85 F x y z
  haveI : Module.Finite F B:=hB
  haveI : Module.Finite F V:=Submodule.finiteDimensional_of_le hVB
  have vEq:ranks D J k = Module.finrank F V:=
    (finrank_quotientSubmodule (layer D J k) ha hd).symm
  have bEq:outer85 (shape4 f) d = Module.finrank F B:=by
    rw [outer85,ite_eq_right hbox]
    exact hB'.symm
  rw [cap85,vEq,bEq,inner85]
  split
  · rw [Nat.sub_zero]
    exact Submodule.finrank_mono hVB
  · rename_i hcut
    let a:=cut.b-d*(shape4 f).b
    let c:=min a (cut.j-d*(shape4 f).j)
    let e:=cut.t-d*(shape4 f).t
    let U:=Box4Submodule F (max a c) c e
    obtain ⟨hU,hU'⟩:=box_info85 F a c e
    haveI : Module.Finite F U:=hU
    have hUB: U ≤ B:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg
      apply mem_box4Submodule_iff.mpr
      simp only [InBox,bank] at cb
      unfold x y z
      unfold c e a at h
      omega
    have hzero:V ⊓ U = ⊥:=by
      apply eq_bot_iff.mpr
      intro g hg
      obtain ⟨hv,hu⟩:=Submodule.mem_inf.mp hg
      change g = 0
      by_contra hne
      have h:=mem_box4Submodule_iff.mp hu
      have ht:=shape4_mul_eq ha hne
      refine mul_ne_zero ha hne (none _ hv ?_)
      unfold InBox
      unfold c e a at h
      omega
    have add:=Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hzero,finrank_bot,add_zero] at add
    have hu:Module.finrank F U = rectFast a c e:=hU'
    have hle:=Submodule.finrank_mono (sup_le hVB hUB)
    change Module.finrank F V ≤ Module.finrank F B - rectFast a c e
    omega

theorem simplex85 (hb:BankColumns J) (k d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈layer D J k, f^d ∣ W) :
    ranks D J k ≤ Proof07.Prefix.simplexFast (32160-d*(shape4 f).b):=by
  rw [ranks,←finrank_quotientSubmodule _ (pow_ne_zero d hf) hd,←Proof07.Prefix.choose_eq]
  apply Part28.simplex_dim
  intro g hg m hm
  have hb' := quotientSubmodule_le_box4_sub (layer_box D hb k) (pow_ne_zero d hf) hg
  rw [Box4Submodule,mem_restrictSupport_iff] at hb'
  have h := (hb' hm).1
  rw [(powered85 hf d).1] at h
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  simpa only [Fin.sum_univ_four] using h

def Chart85 (r:Shape):Prop:=
  ∃ G:Jets F,G ≠ 0 ∧ InBox (shape4 G) r ∧ ∀ i∈D.T,G ∈ D.P i

theorem none85 [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (k a:ℕ)
    (ha:2*K1.p ≤ k*a) (cut r:Shape) (hc:InBox (blockBox cut a) r)
    (hno: ¬ Chart85 D r) :
    ∀ W∈layer D J k, InBox (shape4 W) cut → W=0:=by
  intro W hW hw
  by_contra hn
  obtain ⟨G,hG,hx,hp⟩:=common_block D hht ha hn ((mem_layer D).mp hW).2 hw
  exact hno ⟨G,hG,⟨hx.1.trans hc.1,hx.2.1.trans hc.2.1,hx.2.2.trans hc.2.2⟩,hp⟩

theorem simplexRelax85 (hb:BankColumns J) (k d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈layer D J k, f^d ∣ W) (b:ℕ) (hb':b ≤ (shape4 f).b) :
    ranks D J k ≤ Proof07.Prefix.simplexFast (32160-d*b):=by
  refine (simplex85 D hb k d f hf hd).trans ?_
  rw [←Proof07.Prefix.choose_eq,←Proof07.Prefix.choose_eq]
  exact Nat.choose_le_choose _ (Nat.add_le_add_right
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left d hb') _) _)

/-- Group a whole interval of total degrees. Translating quotient monomials
in the zeroth jet by the excess degree preserves their index and their
last exponent. Use zero loss in the outer last cap and maximal loss in
the inner last cap so that no enumeration of third coordinates is needed. -/
theorem occupancyRelax85 (hb:BankColumns J) (k d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈layer D J k, f^d ∣ W) (cut:Shape)
    (none:∀ W∈layer D J k, InBox (shape4 W) cut → W=0) (cb:InBox cut bank)
    (b j : ℕ) (hb' : b ≤ (shape4 f).b) (hj' : j = (shape4 f).j)
    (ht' : 3*(shape4 f).t ≤ j) :
    ranks D J k ≤ outer85 ⟨b,j,0⟩ d - inner85 ⟨b,j,j/3⟩ d cut:=by
  by_cases hz:layer D J k=⊥
  · rw [ranks,hz,finrank_bot]
    exact Nat.zero_le _
  have hn: ∃ W ∈ layer D J k,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  have ha:=pow_ne_zero d hf
  have hx:=powered85 hf d
  have db:=Nat.mul_le_mul_left d hb'
  have dj:=congrArg (fun x => d*x) hj'
  have dt:=Nat.mul_le_mul_left d (show (shape4 f).t ≤ j/3 by omega)
  have hbox : ¬ (32160 < d*b ∨ 13920 < d*j ∨ 4320 < d*0):=by
    obtain ⟨W,hw,hw0⟩:=hn
    obtain ⟨R,he⟩:=hd W hw
    have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
    have h:=mem_box4Submodule_iff.mp (layer_box D hb k hw)
    have hsum:=shape4_mul_eq ha hr
    rw [← he] at hsum
    omega
  let L:=quotientSubmodule (layer D J k) (f^d)
  let s:=d*(shape4 f).b-d*b
  let R : Jets F := MvPolynomial.X 0 ^ s
  have hX : (MvPolynomial.X (0:Fin 4):Jets F) ≠ 0:=MvPolynomial.X_ne_zero _
  have hR : R ≠ 0 := pow_ne_zero s hX
  have sh : (shape4 R).b = s ∧ (shape4 R).j = 0 ∧ (shape4 R).t = 0:=by
    have hy : (MvPolynomial.X (0:Fin 4):Jets F).weightedTotalDegree (fun i : Fin 4 => i.val) = 0:=by
      simp [MvPolynomial.weightedTotalDegree,MvPolynomial.support_X, Finsupp.weight_single]
    simpa [R,shape4,degreeOf_X_of_ne,hy] using powered85 hX s
  let φ : L →ₗ[F] Jets F := {
    toFun:=fun h => R*h.val
    map_add':=fun h g => mul_add R h.val g.val
    map_smul':=fun c h => mul_smul_comm c R h.val }
  let V:=LinearMap.range φ
  have hi:Function.Injective φ := fun _ _ he => Subtype.ext (mul_left_cancel₀ hR he)
  let x:=32160-d*b
  let y:=13920-d*j
  let z:=4320-d*0
  let B:=Box4Submodule F (max x y) y z
  have hVB:V ≤ B:=by
    intro g hg
    obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hg
    change R*h.val ∈ B
    by_cases h0:h.val=0
    · simp [h0]
    have hq : f^d*h.val ∈ layer D J k:=h.property
    have hw:=mem_box4Submodule_iff.mp (layer_box D hb k hq)
    have h1:=shape4_mul_eq ha h0
    have h2:=shape4_mul_eq hR h0
    apply mem_box4Submodule_iff.mpr
    unfold x y z
    unfold s at sh
    omega
  obtain ⟨hB,hB'⟩:=box_info85 F x y z
  haveI : Module.Finite F B:=hB
  haveI : Module.Finite F V:=Submodule.finiteDimensional_of_le hVB
  have vEq:ranks D J k = Module.finrank F V:=
    (finrank_quotientSubmodule (layer D J k) ha hd).symm.trans
      (LinearMap.finrank_range_of_inj hi).symm
  have bEq:outer85 ⟨b,j,0⟩ d = Module.finrank F B:=by
    rw [outer85,ite_eq_right hbox]
    exact hB'.symm
  rw [vEq,bEq,inner85]
  split
  · rw [Nat.sub_zero]
    exact Submodule.finrank_mono hVB
  · rename_i hcut
    change ¬ (cut.b < d*b ∨ cut.j < d*j ∨ cut.t < d*(j/3)) at hcut
    let a:=cut.b-d*b
    let c:=min a (cut.j-d*j)
    let e:=cut.t-d*(j/3)
    let U:=Box4Submodule F (max a c) c e
    obtain ⟨hU,hU'⟩:=box_info85 F a c e
    haveI : Module.Finite F U:=hU
    have hUB: U ≤ B:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg
      apply mem_box4Submodule_iff.mpr
      simp only [InBox,bank] at cb
      unfold x y z
      unfold c e a at h
      omega
    have hzero:V ⊓ U = ⊥:=by
      apply eq_bot_iff.mpr
      intro g hg
      obtain ⟨hv,hu⟩:=Submodule.mem_inf.mp hg
      obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hv
      change R*h.val = 0
      by_cases h0:h.val=0
      · simp [h0]
      have hq : f^d*h.val ∈ layer D J k:=h.property
      change R*h.val ∈ U at hu
      have hU1:=mem_box4Submodule_iff.mp hu
      have ht:=shape4_mul_eq ha h0
      have hR1:=shape4_mul_eq hR h0
      exfalso
      refine mul_ne_zero ha h0 (none _ hq ?_)
      unfold InBox
      unfold c e a at hU1
      unfold s at sh
      omega
    have add:=Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hzero,finrank_bot,add_zero] at add
    have hu:Module.finrank F U = rectFast a c e:=hU'
    have hle:=Submodule.finrank_mono (sup_le hVB hUB)
    change Module.finrank F V ≤ Module.finrank F B - rectFast a c e
    rw [← hu]
    exact Nat.le_sub_of_add_le (add.symm.trans_le hle)

end
end Koala6979.Part41
