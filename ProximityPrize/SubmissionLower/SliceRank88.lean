import ProximityPrize.SubmissionLower.Clip89
import ProximityPrize.SubmissionLower.Cap86

/-! Nested quotient projections. A lower bound on the exponent of a fixed
irreducible on each successively smaller box allows us to charge only
the projected shell, then apply the next exponent on the core. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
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
    Box4Submodule F x y z = restrictSupport F
      (((tight89 x y z).image mono85):Set (Fin 4 →₀ ℕ)):=by
  have he:Box4Support x y z =
      (((tight89 x y z).image mono85):Set (Fin 4 →₀ ℕ)):=by
    ext m
    let r:Part27.Quad:= ⟨m 3,m 2,m 1,m 0⟩
    have hr:mono85 r = m:=by
      ext i
      fin_cases i <;> simp [mono85,r]
    have hm : m ∈ Box4Support x y z ↔ r ∈ tight89 x y z:=by
      rw [show r=⟨m 3,m 2,m 1,m 0⟩ by rfl,tight89,mem_filter,Part27.rectangle_mem]
      simp only [Box4Support,Set.mem_ofPred_eq]
      rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp)]
      simp [Fin.sum_univ_four,extent89]
      omega
    rw [hm,Finset.mem_coe,Finset.mem_image]
    constructor
    · exact fun h => ⟨r,h,hr⟩
    · rintro ⟨r',h,e⟩
      exact (inj85 (e.trans hr.symm)) ▸ h
  rw [Box4Submodule,he]

private theorem box_info_SliceRank88 (F:Type*) [Field F] (x y z:ℕ) :
    Module.Finite F (Box4Submodule F x y z) ∧
    Module.finrank F (Box4Submodule F x y z) = (tight89 x y z).card:=by
  rw [box_eq85]
  constructor
  · exact restrictSupport_finite (Finset.finite_toSet _)
  · rw [finrank_restrictSupport_finset,Finset.card_image_of_injective _ inj85]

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


theorem simplex88 {A:Submodule F (Jets F)} {x:Shape}
    (hb:A ≤ Box4Submodule F x.b x.j x.t) (d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈A, f^d ∣ W) :
    Module.finrank F A ≤ Proof07.Prefix.simplexFast (x.b-d*(shape4 f).b):=by
  rw [←finrank_quotientSubmodule _ (pow_ne_zero d hf) hd,←Proof07.Prefix.choose_eq]
  apply Part28.simplex_dim
  intro g hg m hm
  have hb' := quotientSubmodule_le_box4_sub hb (pow_ne_zero d hf) hg
  rw [Box4Submodule,mem_restrictSupport_iff] at hb'
  have h := (hb' hm).1
  rw [(powered85 hf d).1] at h
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  simpa only [Fin.sum_univ_four] using h

def narrow89 (x:Shape) (d:ℕ) (cut:Shape):ℕ:=
  if cut.b < d*x.b ∨ cut.j < d*x.j ∨ cut.t < d*x.t then 0 else
    upper89 (cut.b-d*x.b) (cut.j-d*x.j) (cut.t-d*x.t)

theorem multiples89 {T:Submodule F (Jets F)} {x cut:Shape}
    (ht:T ≤ Box4Submodule F cut.b cut.j cut.t)
    {f:Jets F} (hf:f ≠ 0) (hx:InBox x (shape4 f)) {d:ℕ}
    (hd:∀ W ∈ T, f^d ∣ W) :
    Module.finrank F T ≤ narrow89 x d cut:=by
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
  let B:=Box4Submodule F a b c
  obtain ⟨hB,hB'⟩:=box_info_SliceRank88 F a b c
  haveI : Module.Finite F B:=hB
  have hQ:quotientSubmodule T (f^d) ≤ B:=by
    intro g hg
    have h:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub ht ha hg)
    apply mem_box4Submodule_iff.mpr
    unfold a b c
    omega
  rw [narrow89,ite_eq_right hc,← finrank_quotientSubmodule T ha hd]
  exact (Submodule.finrank_mono hQ).trans (hB'.le.trans (tight_range89 a b c).2)

def low89 (x:Shape) (d:ℕ) (cut:Shape):ℕ:=
  if cut.b < d*x.b ∨ cut.j < d*x.j ∨ cut.t < d*x.t then 0 else
    lower89 (cut.b-d*x.b) (cut.j-d*x.j) (cut.t-d*x.t)

theorem step88 {A:Submodule F (Jets F)} {U:Shape}
    (hb:A ≤ Box4Submodule F U.b U.j U.t) (d:ℕ) (f:Jets F) (hf:f ≠ 0)
    (hd:∀ W∈A, f^d ∣ W) (cut:Shape)
    (cb:InBox cut U)
    (b j lo hi : ℕ) (hb' : b ≤ (shape4 f).b) (hj' : j = (shape4 f).j)
    (ht' : lo ≤ (shape4 f).t) (ht'' : (shape4 f).t ≤ hi) :
    Module.finrank F A ≤ narrow89 ⟨b,j,lo⟩ d U - low89 ⟨b,j,hi⟩ d cut +
      Module.finrank F (A ⊓ Box4Submodule F cut.b cut.j cut.t : Submodule F (Jets F)):=by
  by_cases hz:A=⊥
  · rw [hz,finrank_bot]
    exact Nat.zero_le _
  have hn: ∃ W ∈ A,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  have ha:=pow_ne_zero d hf
  have hx:=powered85 hf d
  have db:=Nat.mul_le_mul_left d hb'
  have dj:=congrArg (fun x => d*x) hj'
  have dt:=Nat.mul_le_mul_left d ht'
  have du:=Nat.mul_le_mul_left d ht''
  have hbox : ¬ (U.b < d*b ∨ U.j < d*j ∨ U.t < d*lo):=by
    obtain ⟨W,hw,hw0⟩:=hn
    obtain ⟨R,he⟩:=hd W hw
    have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
    have h:=mem_box4Submodule_iff.mp (hb hw)
    have hsum:=shape4_mul_eq ha hr
    rw [← he] at hsum
    omega
  let L:=quotientSubmodule (A) (f^d)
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
  let x:=U.b-d*b
  let y:=U.j-d*j
  let z:=U.t-d*lo
  let B:=Box4Submodule F x y z
  have hVB:V ≤ B:=by
    intro g hg
    obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hg
    change R*h.val ∈ B
    by_cases h0:h.val=0
    · simp [h0]
    have hq : f^d*h.val ∈ A:=h.property
    have hw:=mem_box4Submodule_iff.mp (hb hq)
    have h1:=shape4_mul_eq ha h0
    have h2:=shape4_mul_eq hR h0
    apply mem_box4Submodule_iff.mpr
    unfold x y z
    unfold s at sh
    omega
  obtain ⟨hB,hB'⟩:=box_info_SliceRank88 F x y z
  haveI : Module.Finite F B:=hB
  haveI : Module.Finite F V:=Submodule.finiteDimensional_of_le hVB
  have vEq:Module.finrank F A = Module.finrank F V:=
    (finrank_quotientSubmodule (A) ha hd).symm.trans
      (LinearMap.finrank_range_of_inj hinj).symm
  have bEq:Module.finrank F B ≤ narrow89 ⟨b,j,lo⟩ d U:=by
    rw [narrow89,ite_eq_right hbox]
    exact hB'.le.trans (tight_range89 x y z).2
  rw [vEq,low89]
  split
  · rw [Nat.sub_zero]
    exact (Submodule.finrank_mono hVB).trans (bEq.trans (Nat.le_add_right _ _))
  · rename_i hcut
    change ¬ (cut.b < d*b ∨ cut.j < d*j ∨ cut.t < d*hi) at hcut
    let a:=cut.b-d*b
    let c:=cut.j-d*j
    let e:=cut.t-d*hi
    let U0:=Box4Submodule F a c e
    obtain ⟨hU,hU'⟩:=box_info_SliceRank88 F a c e
    haveI : Module.Finite F U0:=hU
    have hUB: U0 ≤ B:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg
      apply mem_box4Submodule_iff.mpr
      simp only [InBox] at cb
      unfold x y z
      unfold c e a at h
      omega
    let T:=A ⊓ Box4Submodule F cut.b cut.j cut.t
    have hd' : ∀ W ∈ T,f^d ∣ W:=fun W hw => hd W hw.1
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
    have hsub:V ⊓ U0 ≤ LinearMap.range ψ:=by
      intro g hg
      obtain ⟨hv,hu⟩:=Submodule.mem_inf.mp hg
      obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hv
      have hq : f^d*h.val ∈ A:=h.property
      have ht:f^d*h.val ∈ T:=by
        refine Submodule.mem_inf.mpr ⟨hq,?_⟩
        by_cases h0:h.val=0
        · simp [h0]
        change R*h.val ∈ U0 at hu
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
    have hsmall:=hind.trans (finrank_quotientSubmodule T ha hd').le
    have add:=Submodule.finrank_sup_add_finrank_inf_eq V U0
    have hu:lower89 a c e ≤ Module.finrank F U0:=(tight_range89 a c e).1.trans hU'.symm.le
    have hle:=Submodule.finrank_mono (sup_le hVB hUB)
    change Module.finrank F V ≤ narrow89 ⟨b,j,lo⟩ d U - lower89 a c e +
      Module.finrank F (A ⊓ Box4Submodule F cut.b cut.j cut.t : Submodule F (Jets F))
    refine le_trans (b:=Module.finrank F B - Module.finrank F U0 + Module.finrank F T) ?_ (Nat.add_le_add_right ((Nat.sub_le_sub_right bEq _).trans (Nat.sub_le_sub_left hu _)) _)
    have aux {a b c d e f:ℕ} (h:d+e=a+b) (hle:d≤c) (hb:e≤f) : a ≤ c-b+f:=by omega
    exact aux add hle hsmall

end
end Koala6979.Part41.Slices88
