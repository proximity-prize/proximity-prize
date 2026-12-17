import ProximityPrize.SubmissionLower.Differential86

/-! Rank bound with an exceptional deeper power. We measure the projected
inner part against the subspace forced to contain the large power, while
charging its complement only the difference between the two boxes. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}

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

private theorem box_info_Cap86 (F:Type*) [Field F] (x y z:ℕ) :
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


def narrow86 (x:Shape) (d:ℕ) (cut:Shape):ℕ:=
  if cut.b < d*x.b ∨ cut.j < d*x.j ∨ cut.t < d*x.t then 0 else
    rectFast (cut.b-d*x.b) (cut.j-d*x.j) (cut.t-d*x.t)

theorem multiples86 {T:Submodule F (Jets F)} {x cut:Shape}
    (ht:T ≤ Box4Submodule F cut.b cut.j cut.t)
    {f:Jets F} (hf:f ≠ 0) (hx:InBox x (shape4 f)) {d:ℕ}
    (hd:∀ W ∈ T, f^d ∣ W) :
    Module.finrank F T ≤ narrow86 x d cut:=by
  by_cases hz:T=⊥
  · rw [hz,finrank_bot]
    exact Nat.zero_le _
  have hn : ∃ W ∈ T,W ≠ 0:=by
    by_contra! h
    exact hz (eq_bot_iff.mpr h)
  have ha:=pow_ne_zero d hf
  have hp:=powered85 hf d
  have db:=Nat.mul_le_mul_left d hx.1
  have dj:=Nat.mul_le_mul_left d hx.2.1
  have dt:=Nat.mul_le_mul_left d hx.2.2
  have hc : ¬ (cut.b < d*x.b ∨ cut.j < d*x.j ∨ cut.t < d*x.t):=by
    obtain ⟨W,hw,hw0⟩:=hn
    obtain ⟨R,he⟩:=hd W hw
    have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
    have h:=mem_box4Submodule_iff.mp (ht hw)
    have hsum:=shape4_mul_eq ha hr
    rw [← he] at hsum
    omega
  let a:=cut.b-d*x.b
  let b:=cut.j-d*x.j
  let c:=cut.t-d*x.t
  let B:=Box4Submodule F (max a b) b c
  obtain ⟨hB,hB'⟩:=box_info_Cap86 F a b c
  haveI : Module.Finite F B:=hB
  have hQ:quotientSubmodule T (f^d) ≤ B:=by
    intro g hg
    have h:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub ht ha hg)
    apply mem_box4Submodule_iff.mpr
    unfold a b c
    omega
  rw [narrow86,ite_eq_right hc,← finrank_quotientSubmodule T ha hd]
  exact (Submodule.finrank_mono hQ).trans hB'.le

theorem occupancyRelax86 (hb:BankColumns J) (k d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈layer D J k, f^d ∣ W) (cut:Shape)
    (E:ℕ) (force:∀ W∈layer D J k, InBox (shape4 W) cut → f^E ∣ W)
    (cb:InBox cut bank)
    (b j lo hi : ℕ) (hb' : b ≤ (shape4 f).b) (hj' : j = (shape4 f).j)
    (ht' : lo ≤ (shape4 f).t) (ht'' : (shape4 f).t ≤ hi) :
    ranks D J k ≤ outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d cut +
      narrow86 ⟨b,j,lo⟩ E cut:=by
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
  have dt:=Nat.mul_le_mul_left d ht'
  have du:=Nat.mul_le_mul_left d ht''
  have hbox : ¬ (32160 < d*b ∨ 13920 < d*j ∨ 4320 < d*lo):=by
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
  have hinj:Function.Injective φ := fun _ _ he => Subtype.ext (mul_left_cancel₀ hR he)
  let x:=32160-d*b
  let y:=13920-d*j
  let z:=4320-d*lo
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
  obtain ⟨hB,hB'⟩:=box_info_Cap86 F x y z
  haveI : Module.Finite F B:=hB
  haveI : Module.Finite F V:=Submodule.finiteDimensional_of_le hVB
  have vEq:ranks D J k = Module.finrank F V:=
    (finrank_quotientSubmodule (layer D J k) ha hd).symm.trans
      (LinearMap.finrank_range_of_inj hinj).symm
  have bEq:outer85 ⟨b,j,lo⟩ d = Module.finrank F B:=by
    rw [outer85,ite_eq_right hbox]
    exact hB'.symm
  rw [vEq,bEq,inner85]
  split
  · rw [Nat.sub_zero]
    exact (Submodule.finrank_mono hVB).trans (Nat.le_add_right _ _)
  · rename_i hcut
    change ¬ (cut.b < d*b ∨ cut.j < d*j ∨ cut.t < d*hi) at hcut
    let a:=cut.b-d*b
    let c:=min a (cut.j-d*j)
    let e:=cut.t-d*hi
    let U:=Box4Submodule F (max a c) c e
    obtain ⟨hU,hU'⟩:=box_info_Cap86 F a c e
    haveI : Module.Finite F U:=hU
    have hUB: U ≤ B:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg
      apply mem_box4Submodule_iff.mpr
      simp only [InBox,bank] at cb
      unfold x y z
      unfold c e a at h
      omega
    let T:=layer D J k ⊓ Box4Submodule F cut.b cut.j cut.t
    have hd' : ∀ W ∈ T,f^d ∣ W:=fun W hw => hd W hw.1
    have he' : ∀ W ∈ T,f^E ∣ W:=fun W hw => force W hw.1 (mem_box4Submodule_iff.mp hw.2)
    let L':=quotientSubmodule T (f^d)
    let ψ : L' →ₗ[F] Jets F := {
      toFun:=fun h => R*h.val
      map_add':=fun h g => mul_add R h.val g.val
      map_smul':=fun c h => mul_smul_comm c R h.val }
    have hψ:Function.Injective ψ:=fun _ _ h => Subtype.ext (mul_left_cancel₀ hR h)
    have hv':LinearMap.range ψ ≤ V:=by
      intro g hg
      obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hg
      have hh:f^d*h.val ∈ T:=h.property
      exact LinearMap.mem_range.mpr ⟨⟨h.val,hh.1⟩,rfl⟩
    haveI : Module.Finite F (LinearMap.range ψ):=Submodule.finiteDimensional_of_le hv'
    have hsub:V ⊓ U ≤ LinearMap.range ψ:=by
      intro g hg
      obtain ⟨hv,hu⟩:=Submodule.mem_inf.mp hg
      obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hv
      have hq : f^d*h.val ∈ layer D J k:=h.property
      have ht:f^d*h.val ∈ T:=by
        refine Submodule.mem_inf.mpr ⟨hq,?_⟩
        by_cases h0:h.val=0
        · simp [h0]
        change R*h.val ∈ U at hu
        have hU1:=mem_box4Submodule_iff.mp hu
        have ht:=shape4_mul_eq ha h0
        have hR1:=shape4_mul_eq hR h0
        apply mem_box4Submodule_iff.mpr
        unfold c e a at hU1
        unfold s at sh
        omega
      exact LinearMap.mem_range.mpr ⟨⟨h.val,ht⟩,rfl⟩
    have hind:=Submodule.finrank_mono hsub
    rw [LinearMap.finrank_range_of_inj hψ] at hind
    have htem:=multiples86 (cut:=cut) (T:=T) inf_le_right hf
      (x:=⟨b,j,lo⟩) ⟨hb',hj'.le,ht'⟩ he'
    have hsmall:Module.finrank F (V ⊓ U : Submodule F (Jets F)) ≤ narrow86 ⟨b,j,lo⟩ E cut:=
      hind.trans ((finrank_quotientSubmodule T ha hd').le.trans htem)
    have add:=Submodule.finrank_sup_add_finrank_inf_eq V U
    have hu:Module.finrank F U = rectFast a c e:=hU'
    have hle:=Submodule.finrank_mono (sup_le hVB hUB)
    change Module.finrank F V ≤ Module.finrank F B - rectFast a c e +
      narrow86 ⟨b,j,lo⟩ E cut
    rw [← hu]
    have aux {a b c d e f:ℕ} (h:d+e=a+b) (hle:d≤c) (hb:e≤f) : a ≤ c-b+f:=by omega
    exact aux add hle hsmall

end
end Koala6979.Part41
