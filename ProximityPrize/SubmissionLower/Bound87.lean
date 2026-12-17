import ProximityPrize.SubmissionLower.Shell87

section MergedCap87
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

private theorem box_info_Cap87 (F:Type*) [Field F] (x y z:ℕ) :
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



open Pivot87
private theorem occupancy_generic
    (hb:BankColumns J) (k d:ℕ)
    (cut:Shape) (cb:InBox cut bank) (budget:ℕ)
    (f:Jets F) (hf:f ≠ 0) (hd:∀ W∈layer D J k, f^d ∣ W)
    (b j lo hi : ℕ) (hb' : b ≤ (shape4 f).b) (hj' : j = (shape4 f).j)
    (ht' : lo ≤ (shape4 f).t) (ht'' : (shape4 f).t ≤ hi)
    (pay:∀ (V:Submodule F (Jets F)) [Module.Finite F V],Frame D k ⟨d*b,d*j,d*hi⟩ V →
        Module.finrank F (within V ⟨d*b,d*j,d*hi⟩ cut)≤budget) :
    ranks D J k ≤ outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d cut +
      budget:=by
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
  obtain ⟨hB,hB'⟩:=box_info_Cap87 F x y z
  have : Module.Finite F B:=hB
  have : Module.Finite F V:=Submodule.finiteDimensional_of_le hVB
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
    obtain ⟨hU,hU'⟩:=box_info_Cap87 F a c e
    have : Module.Finite F U:=hU
    have hUB: U ≤ B:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg
      apply mem_box4Submodule_iff.mpr
      simp only [InBox,bank] at cb
      unfold x y z
      unfold c e a at h
      omega

    have frame:Frame D k ⟨d*b,d*j,d*hi⟩ V:=by
      refine ⟨f^d,R,ha,hR,?_⟩
      intro g hg hg0
      obtain ⟨h,rfl⟩:=LinearMap.mem_range.mp hg
      change R*h.val≠0 at hg0
      have hn':h.val≠0:=fun hv=>hg0 (by rw [hv,mul_zero])
      have hq:f^d*h.val∈layer D J k:=h.property
      refine ⟨f^d*h.val,?_,((mem_layer D).mp hq).2,?_⟩
      · change f^d*(R*h.val)=R*(f^d*h.val)
        exact mul_left_comm _ _ _
      · have h1:=shape4_mul_eq ha hn'
        have h2:=shape4_mul_eq hR hn'
        change (shape4 (f^d*h.val)).b≤(shape4 (R*h.val)).b+d*b ∧
          (shape4 (f^d*h.val)).j≤(shape4 (R*h.val)).j+d*j ∧
          (shape4 (f^d*h.val)).t≤(shape4 (R*h.val)).t+d*hi
        unfold s at sh
        omega
    have hsub:V ⊓ U ≤ within V ⟨d*b,d*j,d*hi⟩ cut:=by
      intro g hg
      have h:=mem_box4Submodule_iff.mp hg.2
      refine ⟨hg.1,mem_box4Submodule_iff.mpr ?_⟩
      change (shape4 g).b≤a ∧ (shape4 g).j≤cut.j-d*j ∧ (shape4 g).t≤e
      unfold c at h
      omega
    have hsmall:Module.finrank F (V ⊓ U:Submodule F (Jets F))≤budget:=
      (Submodule.finrank_mono hsub).trans (pay V frame)
    have add:=Submodule.finrank_sup_add_finrank_inf_eq V U
    have hu:Module.finrank F U = rectFast a c e:=hU'
    have hle:=Submodule.finrank_mono (sup_le hVB hUB)
    change Module.finrank F V ≤ Module.finrank F B - rectFast a c e +
      budget
    rw [← hu]
    have aux {a b c d e f:ℕ} (h:d+e=a+b) (hle:d≤c) (hb:e≤f) : a ≤ c-b+f:=by omega
    exact aux add hle hsmall


theorem occupancy87 [CharP F K1.p]
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hb:BankColumns J) (k d:ℕ)
    (hs:0<k) (ht:k≤766) (r:Shape) (no:¬Chart85 D r)
    (f:Jets F) (hf:f ≠ 0) (hd:∀ W∈layer D J k, f^d ∣ W)
    (b j lo hi : ℕ) (hb' : b ≤ (shape4 f).b) (hj' : j = (shape4 f).j)
    (ht' : lo ≤ (shape4 f).t) (ht'' : (shape4 f).t ≤ hi)
    (hbase:InBox ⟨d*b,d*j,d*hi⟩ (cut r k 0 0)) :
    ranks D J k ≤ outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d (cut r k 3 5) +
      bill r k ⟨d*b,d*j,d*hi⟩:=by
  exact occupancy_generic D hb k d _ (cut_bank _ _ _ _) _ f hf hd b j lo hi hb' hj' ht' ht''
    (fun V _ frame => frame.shell hht no hs ht hbase)

end
end Koala6979.Part41

end MergedCap87

section MergedBound87

/-! If every polynomial at an order has a fixed divisor, and the layer
also misses a specified smaller box, only a difference of volumes is
available to its quotient. Combine the prefix loss inequality with a
finite upper Riemann sum on the decreasing remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)


private theorem top_ok86 (k:ℕ) : ∀ n<top86 k, n*mult86 k < K1.p:=by
  intro n hn
  have h:=Nat.mul_le_mul_right (mult86 k) (Nat.le_of_lt_succ hn)
  have he: n*mult86 k ≤ K1.p-1:=h.trans (Nat.div_mul_le_self _ _)
  have : 0 < K1.p:=by decide
  omega

private theorem bump_ok86 (r:Shape) (k d:ℕ) :
    InBox (bump86 r k d) bank ∧
    InBox (blockBox
      ⟨(bump86 r k d).b-d,(bump86 r k d).j-3*d,(bump86 r k d).t-d⟩ (mult86 k)) r:=by
  obtain ⟨_,h⟩:=box_ok86 r k
  have aux {x y z w:ℕ} (h:mult86 k*x/K1.p ≤ z) :
      mult86 k*(min y (x+w)-w)/K1.p ≤ z:=
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega:min y (x+w)-w ≤ x))).trans h
  exact ⟨⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,aux h.1,aux h.2.1,aux h.2.2⟩

open Pivot87
def cost87 (u:ℕ) (r:Shape) (b j lo hi k:ℕ) : ℕ :=
  let c:=box86 r k
  let d:=k+1-u
  if k≤766 ∧ d*b≤c.b ∧ d*j≤c.j ∧ d*hi≤c.t then
    min (cost86 u r b j lo hi k)
      (outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d (cut r k 3 5) +
        bill r k ⟨d*b,d*j,d*hi⟩)
  else cost86 u r b j lo hi k

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem chartByTest87 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 399)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u:ℕ} {r:Shape} {f:Jets F} {b j lo hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {k s z:ℕ} (h:test86 (cost87 u r b j lo hi) k s z = true) : Chart85 D r:=by
  by_contra hno
  have hforce:=forced_power D hd hb hf hp hcommon
  have hcap:∀ k,0 < k → ranks D J k ≤ cost86 u r b j lo hi k:=by
    intro k hk
    have ha:2*K1.p ≤ k * mult86 k:=(Nat.lt_mul_div_succ _ hk).le
    obtain ⟨cb,hc⟩:=box_ok86 r k
    have hnone:=none85 D (J:=J) hht k _ ha _ r hc hno
    unfold cost86
    dsimp only
    split
    · rename_i h
      have hz:layer D J k = ⊥:=by
        apply eq_bot_iff.mpr
        intro W hW
        have hbox:=mem_box4Submodule_iff.mp (layer_box D hb k hW)
        exact hnone W hW ⟨hbox.1.trans h.1,hbox.2.1.trans h.2.1,hbox.2.2.trans h.2.2⟩
      rw [ranks,hz,finrank_bot]
    · refine le_min (simplexRelax85 D hb k _ f hf.ne_zero (hforce k) _ hb') ?_
      by_cases hz:lo=0
      · rw [ite_eq_left hz,ite_eq_left hz]
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ 32161
          (fun W hW hw => (hnone W hW hw).symm ▸ dvd_zero _) cb _ _ _ _ hb' hj hlow hhigh
      · rw [ite_eq_right hz,ite_eq_right hz]
        have ht : 0 < f.degreeOf 3:=(Nat.pos_of_ne_zero hz).trans_le hlow
        obtain ⟨cb',hc'⟩:=bump_ok86 r k (k+1-u)
        have hder:=derivative_obstruction86 D hht ha (top_ok86 k) hf ht
          ((degreeOf_le_totalDegree f 3).trans_lt hp) (hforce k)
          (cut:=bump86 r k (k+1-u)) hc' hno
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ _ hder cb' _ _ _ _ hb' hj hlow hhigh
  have hcap':∀ k,0 < k → ranks D J k ≤ cost87 u r b j lo hi k:=by
    intro k hk
    unfold cost87
    dsimp only
    split
    · rename_i h
      refine le_min (hcap k hk) ?_
      apply occupancy87 D hht hb k _ hk h.1 r hno f hf.ne_zero (hforce k) b j lo hi hb' hj hlow hhigh
      rw [cut_zero]
      exact h.2
    exact hcap k hk
  exact test_bad86 (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs hcap' h

end
end Koala6979.Part41


end MergedBound87
