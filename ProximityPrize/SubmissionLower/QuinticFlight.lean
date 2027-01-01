import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.SectionDiscount
import ProximityPrize.SubmissionLower.SectionBalanced
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.FlowTileSum
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
theorem map_multiple(π:MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
  (f:MvPolynomial σ K)(U:Submodule K (MvPolynomial σ K)):
  (multiple f U).map π.toLinearMap=multiple (π f) (U.map π.toLinearMap):=by
 ext p
 constructor
 · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
   exact⟨π u,⟨u,hu,rfl⟩,(map_mul π f u).symm⟩
 · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
   exact⟨f*u,⟨u,hu,rfl⟩,map_mul π f u⟩
variable[Fintype σ][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.axis_rank_primitive(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A)(x:τ)(c:K)
  (f:MvPolynomial σ K):
  finrank K ((multiple f V).map (axis (e (.inl x)) c).toLinearMap) ≤
   (∏i,(gone j A i+1))*finrank (Param K ν)
    ((liftSystem (Param K ν) (generic e K) (multiple f V)).map
     (axis x (algebraMap K (Param K ν) c)).toLinearMap):=by
 rw[map_multiple]
 by_cases he:axis (e (.inl x)) c f=0
 · rw[he]
   have hz:multiple (0:MvPolynomial σ K)
     (V.map (axis (e (.inl x)) c).toLinearMap)= ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨g,_,rfl⟩
    change (0:MvPolynomial σ K)*g∈(⊥ : Submodule K _)
    rw[zero_mul]
    exact zero_mem _
   rw[hz,finrank_bot]
   exact Nat.zero_le _
 have hn:axis x (algebraMap K (Param K ν) c) (generic e K f)≠0:=by
  rw[←generic_axis]
  exact(map_ne_zero_iff _ (generic_injective e K)).mpr he
 rw[rank_multiple_eq he,lift_multiple,map_multiple,rank_multiple_eq hn]
 exact h.axis_rank ord hv x c
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.JointCut
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module Koala29.Sections
open scoped Classical
local notation "A₀" => Atlas71.Physical.Revised.limits
local notation "P₂" => liftSystem (Generic 2) (generic slots Ω)
variable{ρ:Type*}{U V:System}{p:Projection}{r:ℚ}{d:ℕ→ℕ}
/-- Jet index of a non-seed direction. -/
def jet(x:Fin 4):Fin 3:=
 Sum.elim id (fun _=>0) (fourSlots.symm x)
def jets(s:Finset ρ)(j:ρ→Fin 4):=
 s.filter (fun i=>j i≠seedSlot fourSlots 0)
theorem jet_id(x:Fin 4)(hx:x≠seedSlot fourSlots 0):
  xSlot fourSlots (jet x)=x:=by
 obtain⟨a,rfl⟩:=fourSlots.surjective x
 cases a with
 | inr i=>exact(hx (by rw[Subsingleton.elim i 0];rfl)).elim
 | inl k=>simp[jet,xSlot]
theorem jets_mult(s:Finset ρ)(j:ρ→Fin 4)(z:Fin 3):
  multiplicity (jets s j) (fun i=>jet (j i)) (xSlot threeSlots z) =
  multiplicity s j (xSlot fourSlots z):=by
 unfold Koala29.Sections.multiplicity
 congr 1
 ext i
 simp only[jets,Finset.mem_filter]
 have he:xSlot threeSlots z=z:=by fin_cases z<;>rfl
 constructor
 · rintro ⟨⟨hi,hj⟩,hk⟩
   rw[he] at hk
   exact⟨hi,by simpa only[hk] using (jet_id (j i) hj).symm⟩
 · rintro ⟨hi,hj⟩
   rw[hj,he]
   exact⟨⟨hi,by simp[xSlot,seedSlot]⟩,by simp[jet,xSlot]⟩
theorem axis_bound{a b:ℕ}
  (s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (xSlot fourSlots 0)=88)
  (h₁:multiplicity s j (xSlot fourSlots 1)=43)
  (h₂:multiplicity s j (xSlot fourSlots 2)=0)
  (h₃:a*(88+43+0)≤b*88024)
  (h₄:a*(43+2*0)≤b*28896)
  [Module.Finite Ω U]
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d):
  2*(a*∑i∈jets s j,finrank (Generic 2)
   ((P₂ U).map (axis (jet (j i)) (algebraMap Ω (Generic 2) (c i))).toLinearMap)) ≤
  b*d 2:=by
 have hb:=balanced threeSlots (rest orderBoth A₀) (jets s j)
  (fun i=>jet (j i)) (fun i=>algebraMap Ω (Generic 2) (c i)) (a:=a) (b:=b)
  (by rw[jets_mult,jets_mult,jets_mult,h₀,h₁,h₂];exact h₃)
  (by rw[jets_mult,jets_mult,h₁,h₂];exact h₄)
  (fun i=>Fin.elim0 i)
 exact axis_rank_bound (jets s j) (fun i=>jet (j i))
  (fun i=>algebraMap Ω (Generic 2) (c i)) q.size (by decide) q.stage hb
def widths(f:R):=(wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1)
theorem jet_rank(p:Projection)(i:Fin 4)(hi:i≠seedSlot fourSlots 0)
  (c:Ω)(z f:R)(ht:Attains slots V f)[Module.Finite Ω V]
  (he:multiple z V=U):
  finrank Ω (U.map (axis (p.e (.inl i)) c).toLinearMap) ≤
  widths f*finrank (Generic 2)
   ((P₂ U).map (axis (jet i) (algebraMap Ω (Generic 2) c)).toLinearMap):=by
 have hr:=alignBoth.axis_rank_primitive MonomialOrder.lex ht.2 (jet i) c z
 have hm:p.e (.inl i)=slots (.inl (jet i)):=by
  change p.e (.inl i)=xSlot slots (jet i)
  simpa only[jet_id _ hi] using p.h.jet (jet i)
 rw[he,Fin.prod_univ_two] at hr
 rw[hm]
 exact hr
private theorem num_sum{a b m z:ℕ}(hb:2*(69200*b)≤103*z)
  (hx:a≤ m*b):2*(69200*a)≤ m*(103*z):=by
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hx)).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m hb
theorem jet_sum(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (xSlot fourSlots 0)=88)
  (h₁:multiplicity s j (xSlot fourSlots 1)=43)
  (h₂:multiplicity s j (xSlot fourSlots 2)=0)
  [Module.Finite Ω U]
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d)
  (z f:R)(ht:Attains slots V f)[Module.Finite Ω V]
  (he:multiple z V=U):
  2*(69200*∑i∈jets s j,
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap)) ≤
  widths f*(103*d 2):=by
 have hb:=axis_bound (a:=69200) (b:=103) s j c h₀ h₁ h₂
  (by decide) (by decide) q
 have hx:=Finset.sum_le_sum (s:=jets s j)
  (fun i hi=>jet_rank p (j i) (Finset.mem_filter.mp hi).2 (c i) z f ht he)
 rw[←Finset.mul_sum] at hx
 exact num_sum hb hx
end Iris71.Geo.JointCut
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{K σ:Type} [Field K]{U V:Submodule K (MvPolynomial σ K)}
private theorem seed_kernel(W:Submodule K (MvPolynomial σ K))[Module.Finite K W]
  (f:MvPolynomial σ K →ₗ[K] MvPolynomial σ K):
  finrank K (W.map f)+finrank K (W⊓LinearMap.ker f:Submodule K (MvPolynomial σ K)) =
   finrank K W:=by
 have h:=(f.domRestrict W).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(W.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict W)).map W.subtype=W⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
private theorem seed_growth{W:Submodule K (MvPolynomial σ K)} [Module.Finite K W]
  (x:σ)(c:K)(hU:U≤W)(hV:V≤W)(hm:∀p∈U,MvPolynomial.X x*p∈W):
  finrank K U+finrank K (V.map (axis x c).toLinearMap)≤finrank K W:=by
 let g:=factor x c
 let φ:=(axis x c).toLinearMap
 have hmul:U.map (LinearMap.mulLeft K g)≤W⊓LinearMap.ker φ:=by
  rintro _ ⟨p,hp,rfl⟩
  constructor
  · change (MvPolynomial.X x-C c)*p∈W
    rw[sub_mul,C_mul']
    exact W.sub_mem (hm p hp) (W.smul_mem c (hU hp))
  · change axis x c (factor x c*p)=0
    rw[_root_.map_mul,axis_factor,zero_mul]
 have hinj:Function.Injective (LinearMap.mulLeft K g):=fun _ _ h=>
  mul_left_cancel₀ (factor_ne x c) h
 have hr:=(U.equivMapOfInjective (LinearMap.mulLeft K g) hinj).finrank_eq
 have hm':=Submodule.finrank_mono hmul
 have hv':=Submodule.finrank_mono (Submodule.map_mono (f:=φ) hV)
 have hc:=seed_kernel W φ
 change finrank K U+finrank K (V.map φ)≤finrank K W
 omega
variable{e:(Fin 3 ⊕ Fin 2) ≃ σ}{D w:ℕ}{A:Fin 2→ℕ}
private theorem seed_box(e:(Fin 3 ⊕ Fin 2) ≃ σ)(j:Fin 2):
  (MvPolynomial.X (seedSlot e j):MvPolynomial σ K) ∈
   boxSpace e K 0 0 (fun i=>if i=j then 1 else 0):=by
 apply(monomial_mem_restrictSupport K).mpr
 left
 fin_cases j<;>simp[box,xSlot,seedSlot,Finsupp.single_apply]
private theorem extend_seed[Module.Finite K V](hV:V≤boxSpace e K D w A)
  (j:Fin 2)(c:K)(n:ℕ):
  ∃W:Submodule K (MvPolynomial σ K),Module.Finite K W∧V≤W ∧
   W≤boxSpace e K D w (fun i=>A i+if i=j then n else 0) ∧
   (∀p∈W,generic e K p∈liftSystem (Param K (Fin 2)) (generic e K) V) ∧
   n*finrank K (V.map (axis (seedSlot e j) c).toLinearMap)≤finrank K W:=by
 induction n with
 | zero=>
  refine⟨V,inferInstance,le_rfl,?_,fun _ hp=>change_mem _ _ hp,by simp⟩
  simpa using hV
 | succ n ih=>
  obtain⟨U,hf,hU,hu,hg,hr⟩:=ih
  letI:Module.Finite K U:=hf
  let x:=seedSlot e j
  let W:=U⊔U.map (LinearMap.mulLeft K (MvPolynomial.X x))
  letI:Module.Finite K W:=by unfold W;infer_instance
  have hu':U≤W:=le_sup_left
  refine⟨W,inferInstance,hU.trans hu',?_,?_,?_⟩
  · refine sup_le (hu.trans (box_incl e le_rfl le_rfl ?_)) ?_
    · intro i
      split<;>omega
    rintro _ ⟨p,hp,rfl⟩
    apply box_incl e (show 0+D≤D by omega) (show 0+w≤w by omega) _
     (box_mul e (seed_box e j) (hu hp))
    intro i
    split<;>omega
  · intro p hp
    obtain⟨f,hf,g,⟨a,ha,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
    rw[_root_.map_add]
    apply Submodule.add_mem _ (hg _ hf)
    change generic e K (seedPoly e K j*a)∈_
    rw[_root_.map_mul,generic_right,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hg _ ha)
  · rw[Nat.succ_mul]
    apply le_trans (Nat.add_le_add_right hr _)
    exact seed_growth _ c hu' (hU.trans hu') (fun p hp=>
     (show U.map (LinearMap.mulLeft K (MvPolynomial.X x))≤W from le_sup_right) ⟨p,hp,rfl⟩)
theorem seed_bound{a b c:ℕ}(h:∀n:ℕ,n*a≤(c+n)*b):a≤b:=by
 by_contra! hl
 have hs:=h (c*b+1)
 have ht:=Nat.mul_le_mul_left (c*b+1) (show b+1≤a by omega)
 rw[Nat.add_mul c] at hs
 rw[Nat.mul_add,mul_one] at ht
 omega
end Atlas71.Multi
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala29.Sections Module
open scoped Classical
theorem seed_axis_rank{V:System} [Module.Finite Ω V]
  (hv:V≤boxSpace slots Ω 88021 28892 Revised.limits)
  (j:Fin 2)(c:Ω):
  finrank Ω (V.map (axis (seedSlot slots j) c).toLinearMap) ≤
   (Revised.limits (1-j)+1) *
    finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) V):=by
 apply seed_bound (c:=Revised.limits j+1)
 intro n
 obtain⟨W,hf,_,hw,hg,hr⟩:=extend_seed hv j c n
 letI:Module.Finite Ω W:=hf
 have hle:liftSystem (Generic 2) (generic slots Ω) W ≤
   liftSystem (Generic 2) (generic slots Ω) V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact hg p hp
 have h:=alignBoth.rank MonomialOrder.lex hw
 rw[Fin.prod_univ_two] at h
 have hp:(gone orderBoth (fun i=>Revised.limits i+if i=j then n else 0) 0+1) *
   (gone orderBoth (fun i=>Revised.limits i+if i=j then n else 0) 1+1) =
   (Revised.limits j+1+n)*(Revised.limits (1-j)+1):=by
  have ho (u:Fin 2):orderBoth (.inr u)=u:=by fin_cases u<;>rfl
  fin_cases j<;>norm_num[gone,ho,Revised.limits]<;>ring
 rw[hp] at h
 rw[←Nat.mul_assoc (Revised.limits j+1+n)]
 exact hr.trans (h.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)))
end Iris71.Geo
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.JointCut
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module Koala29.Sections
open scoped Classical
local notation "A₀" => Atlas71.Physical.Revised.limits
local notation "P₂" => liftSystem (Generic 2) (generic slots Ω)
local notation "C₂" => (3120000*276800)
variable{ρ:Type*}{U V:System}{p:Projection}{r:ℚ}{d:ℕ→ℕ}
theorem seed_sum(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₃:69200*multiplicity s j (seedSlot fourSlots 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤boxSpace slots Ω 88021 28892 A₀):
  69200*∑i∈s.filter (fun i=>j i=seedSlot fourSlots 0),
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
  103*C₂*finrank (Generic 2) (P₂ U):=by
 let t:=s.filter (fun i=>j i=seedSlot fourSlots 0)
 let u:=p.o (.inl 0)
 have h (i) (hi:i∈t):
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
   (A₀ (1-u)+1)*finrank (Generic 2) (P₂ U):=by
  rw[(Finset.mem_filter.mp hi).2,p.h.seed]
  exact seed_axis_rank hv u (c i)
 have he (v:Fin 2):(A₀ v+1)*(A₀ (1-v)+1)=C₂:=by
  fin_cases v<;>decide
 apply(Nat.mul_le_mul_left _ (Finset.sum_le_sum h)).trans
 rw[sum_const,smul_eq_mul,←mul_assoc]
 have hem:Koala29.Sections.multiplicity s j (seedSlot fourSlots 0)=t.card:=by
  unfold Koala29.Sections.multiplicity
  congr 1
  ext i;simp only[t,Finset.mem_filter]
 rw[hem] at h₃
 apply(Nat.mul_le_mul_right _ h₃).trans
 rw[←he u]
 simp only[u,mul_assoc,le_refl]
theorem joint_nat(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (xSlot fourSlots 0)=88)
  (h₁:multiplicity s j (xSlot fourSlots 1)=43)
  (h₂:multiplicity s j (xSlot fourSlots 2)=0)
  (h₃:69200*multiplicity s j (seedSlot fourSlots 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤boxSpace slots Ω 88021 28892 A₀)
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d)
  (z f:R)(ht:Attains slots V f)[Module.Finite Ω V]
  (he:multiple z V=U):
  2*(69200*finrank Ω U)≤2*(69200*finrank Ω (discount U
   (∏i∈s,Koala29.Sections.factor (p.e (.inl (j i))) (c i)))) +
   widths f*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U)):=by
 have hp':Set.InjOn (fun i=>(p.e (.inl (j i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hp hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=slice_rank_sum U s (fun i=>p.e (.inl (j i))) c hp'
 rw[←Finset.sum_filter_add_sum_filter_not s (fun i=>j i=seedSlot fourSlots 0)] at hs
 have hjet:=jet_sum p s j c h₀ h₁ h₂ q z f ht he
 have hsd:=seed_sum p s j c h₃ hv
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hs)).trans
 rw[mul_add 69200,mul_add 69200,mul_add 2,mul_add 2,add_assoc,
  add_comm (widths f*(103*d 2))]
 exact add_le_add (le_refl _) (add_le_add (Nat.mul_le_mul_left 2 hsd) hjet)
private theorem joint_arith{a a' w b c:ℕ}{u v:ℚ}
  (ha:2*(69200*a)≤2*(69200*a')+w*(103*b)+2*(103*C₂*c))
  (hb:(w:ℚ)≤u*C₂)
  (hc:6*(c:ℚ)/92151602049024≤v):
  6*(a:ℚ)/(92151602049024*C₂) ≤
  6*(a':ℚ)/(92151602049024*C₂) +
   103/69200*(3*u*((b:ℚ)/92151602049024)+v):=by
 have ha':=Nat.cast_le (α:=ℚ) |>.mpr ha
 push_cast at ha'
 linarith only[ha',mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) b),hc]
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem joint_rat{W:System}{w:ℕ}{u:ℚ}
  (hv:U≤boxSpace slots Ω 88021 28892 A₀)
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d)
  (hw:(w:ℚ)≤u*C₂)
  (ha:2*(69200*finrank Ω U)≤2*(69200*finrank Ω W) +
   w*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U))):
  Lens.localMass U≤Lens.localMass W+103/69200*(3*u*ratio d 2+ratio d 3):=by
 have hm:6*(finrank (Generic 2) (P₂ U):ℚ)/92151602049024≤ratio d 3:=by
  simpa using q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
 have h0:d 0=92151602049024:=by rw[q.volume];norm_num
 have hh:=joint_arith ha hw hm
 have hv₂:ratio d 2=(d 2:ℚ)/92151602049024:=by rw[ratio,h0];norm_num
 rw[hv₂]
 norm_num[Lens.localMass,Fin.prod_univ_two] at hh ⊢
 exact hh
variable{a:ℕ→ℕ}
theorem width_ratio(p:Projection)(hp:p=firstProjection∨p=secondProjection)
  {z f:R}(hz:z≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (he:multiple z V=U)
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d)
  (h:LayerData fourSlots (rest p.o A₀)
   (liftSystem (Generic 1) (generic p.e Ω) U) 4 r a):
  4*ratio a 1-3*ratio d 1 =
   ((wt (seedF slots (p.o (.inl 0))) f:ℚ)+1)/((A₀ (p.o (.inl 0)):ℚ)+1):=by
 subst U
 rcases hp with rfl|rfl
 · change _=((wt (seedF slots 1) f:ℚ)+1)/(((276799:ℕ):ℚ)+1)
   rw[tuned_transverse_width hz hpr hf ht q h];norm_num
 · change _=((wt (seedF slots 0) f:ℚ)+1)/(((3119999:ℕ):ℚ)+1)
   rw[other_width hz hpr hf ht q h];norm_num
theorem width_box(i:Fin 2){f:R}(hf:f∈V)
  (hv:V≤boxSpace slots Ω 88021 28892 A₀):
  (widths f:ℚ)≤((wt (seedF slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)*C₂:=by
 have h:=((box_mem slots).mp (hv hf)).2.2
 have h₀:(wt (seedF slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (seedF slots 0) f≤3119999 from h 0)
 have h₁:(wt (seedF slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (seedF slots 1) f≤276799 from h 1)
 rw[widths,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
 fin_cases i
 · change _≤((wt (seedF slots 0) f:ℚ)+1)/(((3119999:ℕ):ℚ)+1)*C₂
   norm_num
   linarith only[mul_le_mul_of_nonneg_left h₁
    (show(0:ℚ)≤(wt (seedF slots 0) f:ℚ)+1 by positivity)]
 · change _≤((wt (seedF slots 1) f:ℚ)+1)/(((276799:ℕ):ℚ)+1)*C₂
   norm_num
   linarith only[mul_le_mul_of_nonneg_right h₀
    (show(0:ℚ)≤(wt (seedF slots 1) f:ℚ)+1 by positivity)]
theorem width_scaled{k:ℕ}{g z f:R}(i:Fin 2)
  (hg:g≠0)(hx:A₀ i+1≤672*wt (seedF slots i) g)
  (hz:z≠0)(hf:f≠0)
  (hv:g^k*(z*f)∈boxSpace slots Ω 88021 28892 A₀):
  ((wt (seedF slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)≤1-(k:ℚ)/672:=by
 have hs:=((box_mem slots).mp hv).2.2 i
 have hm {u v:R} (hu:u≠0) (hv:v≠0):
   wt (seedF slots i) (u*v)=wt (seedF slots i) u+wt (seedF slots i) v:=
  sup_weight_mul_field _ (seedF_add slots i) hu hv
 rw[hm (pow_ne_zero k hg) (mul_ne_zero hz hf),hm hz hf,wt_pow (seedF_add slots i) hg] at hs
 have h₁:(k:ℚ)*((A₀ i:ℚ)+1)≤k*(672*(wt (seedF slots i) g:ℚ)):=by
  exact_mod_cast Nat.mul_le_mul_left k hx
 have h₂:(k:ℚ)*(wt (seedF slots i) g:ℚ)+(wt (seedF slots i) f:ℚ)≤(A₀ i:ℚ):=by
  exact_mod_cast (show k*wt (seedF slots i) g+wt (seedF slots i) f≤A₀ i by omega)
 apply(div_le_iff₀ (by positivity:0<(A₀ i:ℚ)+1)).2
 linarith only[h₁,h₂]
set_option maxHeartbeats 3500000 in
theorem joint_step(p:Projection)(hpp:p=firstProjection∨p=secondProjection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (xSlot fourSlots 0)=88)
  (h₁:multiplicity s j (xSlot fourSlots 1)=43)
  (h₂:multiplicity s j (xSlot fourSlots 2)=0)
  (h₃:69200*multiplicity s j (seedSlot fourSlots 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤boxSpace slots Ω 88021 28892 A₀)
  (q:LayerData threeSlots (rest orderBoth A₀) (P₂ U) 3 r d)
  (h:LayerData fourSlots (rest p.o A₀)
   (liftSystem (Generic 1) (generic p.e Ω) U) 4 r a)
  (g:R)(hge:(∏i∈s,Koala29.Sections.factor (p.e (.inl (j i))) (c i))=g)
  (hg:g≠0)(hx:A₀ (p.o (.inl 0))+1≤672*wt (seedF slots (p.o (.inl 0))) g)
  (k:ℕ)(hv':U≤discount (boxSpace slots Ω 88021 28892 A₀) (g^k)):
  0≤4*ratio a 1-3*ratio d 1 ∧
  4*ratio a 1-3*ratio d 1≤1-(k:ℚ)/672 ∧
  Lens.localMass U≤Lens.localMass (discount U g) +
   103/69200*(3*(4*ratio a 1-3*ratio d 1)*ratio d 2+ratio d 3):=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 2) (generic slots Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨z,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U z
 have hV:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple z V=U:=multiple_discount U hdiv
 have hw:=width_ratio p hpp hc hpr hf ht he q h
 have hcut:=joint_nat p s j c hp h₀ h₁ h₂ h₃ hv q z f ht he
 rw[hge] at hcut
 rw[hw]
 exact⟨by positivity,
  width_scaled (p.o (.inl 0)) hg hx hc ht.1 (hv' (show z*f∈U from hf)),
  joint_rat hv q (width_box _ hf hV) hcut⟩
end Iris71.Geo.JointCut
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => Atlas71.Physical.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height nb14 weight_jet weight_idx weight_seed)
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem joint_exposed
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=rest o CapA)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  localMass U₁≤localMass U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,prod_split o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change localMass U₁≤localMass U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[localMass,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
local instance:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{s₀ t a T:ℚ}
set_option maxHeartbeats 6600000 in
theorem joint_capture(p₀:Projection)(hpp:p₀=firstProjection∨p₀=secondProjection)
  (dc:p₀.ClockSites N C z s₀ δ b)
  (hQ:Q≤dc.paid)
  (hbox:N.V j₀≤boxSpace slots Ω 88021 28892 CapA)
  (hrank:x≤localMass (N.V j₀))
  (hj:j₀≤N.T)(hu:z<(j₀:ℚ)/unitC C)
  (mov:baseProjection.Witness N C j₀ t a T):
  JointSlices x (j₀/unitC C-z) s₀ δ b Q (j₀/unitC C) t a T:=by
 obtain⟨sites,hsites,hmove⟩:=mov
 let targets:=sites ∪ dc.U.image (fun i=>(p₀.image (dc.M i)).comap p₀.π)
 have hp:∀J∈targets,J.IsPrime:=by
  intro J hJ
  rcases Finset.mem_union.mp hJ with h|h
  · exact hsites J h
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  exact(dc.site i hi 0).prime.comap _
 have hA:=p₀.h
 let l₀:=p₀.lens
 have hlim:l₀.lim=rest p₀.o CapA:=rfl
 have hhlim:∀i,CapA i+1=3120000∨CapA i+1=276800:=by
  intro i;fin_cases i<;>decide
 let r:Fin 4→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>if CapA (p₀.o (.inl j))+1=3120000 then 4643 else 412) (fourSlots.symm x)
 have rx (i:Fin 3):r (xSlot fourSlots i)= ![88,43,0] i:=by simp[r,xSlot]
 have rs (i:Fin 1):r (seedSlot fourSlots i) =
   if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412:=by simp[r,seedSlot]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=choose_sections p₀.e r targets hp
 let g:R:= ∏i∈s,Koala29.Sections.factor (p₀.e (.inl (j i))) (c i)
 have gj:wt (jetF slots) g=131:=by
  unfold g
  rw[weights _ (jetF_add slots),weight_jet hA r,rx,rx,rx];rfl
 have gi:wt (idxF slots) g=43:=by
  unfold g
  rw[weights _ (idxF_add slots),weight_idx hA r,rx,rx];rfl
 have gs (i:Fin 1):wt (seedF slots (p₀.o (.inl i))) g =
   if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412:=by
  unfold g
  rw[weights _ (seedF_add slots _),weight_seed hA r i]
  exact rs i
 let V:=fun k:ℕ=>discount (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else localMass (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change localMass (V 672)=0
   rw[hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl (sub_nonpos.mpr h)
 unfold JointStep
 right
 have hL:L k≤localMass (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=localMass (V (k+1)):=by simp[L]
 have hM:0<localMass (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold localMass
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.box_scaled hhlim hg gj gi gs hbox hk.le
 letI:=(box_good slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex (Fintype.card_fin 4) hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412)≤b*(CapA (p₀.o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (discount (V k) g) +
    b*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1):=by
  have hab:=Koala29.Sections.balanced fourSlots (rest p₀.o CapA) s j
   (fun i=>algebraMap Ω (Generic 1) (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=paddedBox fourSlots (Generic 1) (rest p₀.o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
 have dh:=discountAB 69200 103 Dp Dp
  (by intro i;rcases hhlim (p₀.o (.inl i)) with hi|hi<;>rw[hi]<;>decide)
 have hnext:discount (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (discount (V k) g) +
  103*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:LayerData fourSlots l₀.lim (liftSystem (Generic 1) l₀.π (V k))
   (l₀.n+2) (localMass (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.joint_exposed p₀.o hlim p dh
 obtain⟨d₃,p₃⟩:=alignBoth.data MonomialOrder.lex (Fintype.card_fin 3) hv hM le_rfl
 have hpw (i:Ideal R) (hi:i∈targets):g^k∉i:=
  fun z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 have hkk:(k:ℚ)<672:=by exact_mod_cast hk
 have hr₀:0≤1-(k:ℚ)/672:=by linarith only[hkk]
 have hfit₃:=(alignBoth.box_scaled hhlim hg gj gi (fun i=>Fin.elim0 i) hbox hk.le).2.2
 obtain⟨hs₁,hs₂⟩:=hmove hM hr₀ (pow_ne_zero k hg) le_rfl hv
  (fun i hi=>hpw i (Finset.mem_union_left _ hi)) p₃ hfit₃
 have hx:CapA (p₀.o (.inl 0))+1≤672*wt (seedF slots (p₀.o (.inl 0))) g:=by
  rw[gs 0]
  rcases hhlim (p₀.o (.inl 0)) with e|e<;>rw[e]<;>decide
 have h₃:69200*Koala29.Sections.multiplicity s j (seedSlot fourSlots 0) ≤
   103*(CapA (p₀.o (.inl 0))+1):=by
  rw[mults,rs 0]
  rcases hhlim (p₀.o (.inl 0)) with e|e<;>rw[e]<;>decide
 obtain⟨he₀,he₁,he₂⟩:=JointCut.joint_step p₀ hpp s j c pair
  (by rw[mults];exact rx 0)
  (by rw[mults];exact rx 1)
  (by rw[mults];exact rx 2)
  h₃ hv p₃ p g rfl hg hx k
  (by intro f hf;exact hbox (show g^k*f∈N.V j₀ from hf))
 rw[hnext] at he₂
 have cl:ClockStep (j₀/unitC C-z) s₀ δ b Q (1-(k:ℚ)/672)
   (ratio d 1) (ratio d 2) (ratio d 3):=by
  have hh:ClockStep (j₀/unitC C-z) s₀ δ b dc.paid (1-(k:ℚ)/672)
    (ratio d 1) (ratio d 2) (ratio d 3):=by
   refine dc.clock.child_discount_clock (L:=fun i=>p₀.image (dc.M i))
    (q:=dc.q) (k:=dc.k) (ℓ:=dc.ℓ) hj hd rfl hu dc.gap dc.pos dc.wide dc.base
    dc.anti ?_ dc.small dc.nonneg dc.capped (pow_ne_zero k hg) le_rfl ?_ hr₀ ?_ hfit
   · intro i hi
     rw[hd.volume]
     exact dc.site i hi _
   · intro i hi
     exact hpw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
   · exact sub_le_self _ (by positivity)
  obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
  have hs:=dc.gap
  have hp:=dc.pos
  have ht:=sub_pos.mpr hu
  refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
  gcongr
 have hpd (i:ℕ) (hi:i≤3):0<ratio d₃ i:=by
  unfold ratio
  exact div_pos (Nat.cast_pos.mpr (p₃.stage.positive i hi))
   (Nat.cast_pos.mpr (p₃.stage.positive 0 Dp))
 refine⟨ratio d 1,ratio d 2,ratio d 3,ratio d₃ 1,ratio d₃ 2,ratio d₃ 3,
  cl,hpd 1 Dp,hs₁,hpd 2 Dp,p₃.three.hodge₁,(hpd 3 Dp).le,
  p₃.hodge 1 Dp,he₀,he₁,?_,?_,hs₂⟩
 · rw[hN]
   apply sub_le_iff_le_add'.mpr
   exact hL.trans step
 · rw[hN]
   exact sub_le_iff_le_add'.mpr (hL.trans he₂)
end Lens
end Iris71.Geo
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => Atlas71.Physical.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height nb14 weight_jet weight_idx weight_seed)
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem clock_exposed
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=rest o CapA)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  localMass U₁≤localMass U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,prod_split o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change localMass U₁≤localMass U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[localMass,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
theorem capture(hco:l₀.Coherent)
  (hbox:N.V j₀≤boxSpace slots Ω 88021 28892 CapA)
  (hrank:x≤localMass (N.V j₀))
  (targets:Finset (Ideal R))(hp:∀i∈targets,i.IsPrime):
  ∃L:ℕ→ℚ,L 0=x∧L 672=0∧ ∀k<672,
   L k≤L (k+1)∨ ∃(g:R) (V:System) (d:ℕ→ℕ),
   L k≤L (k+1)+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) ∧
   LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V) (l₀.n+2) (localMass V) d ∧
   g≠0∧V=discount (N.V j₀) g∧(∀i∈targets,g∉i) ∧
   (∀f∈enlarge (liftSystem Fν l₀.π V),
    (wt (jetF l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*88024 ∧
    (wt (idxF l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*28896 ∧
    ∀i,(wt (seedF l₀.u i) f:ℚ)≤(1-(k:ℚ)/672)*((l₀.lim i:ℚ)+1)):=by
 obtain⟨o,hA,hlim⟩:=hco
 have hhlim:∀i,CapA i+1=3120000∨CapA i+1=276800:=by
  intro i;fin_cases i<;>decide
 let r:τ→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>if CapA (o (.inl j))+1=3120000 then 4643 else 412) (l₀.u.symm x)
 have rx (i:Fin 3):r (xSlot l₀.u i)= ![88,43,0] i:=by simp[r,xSlot]
 have rs (i:ι):r (seedSlot l₀.u i) =
   if CapA (o (.inl i))+1=3120000 then 4643 else 412:=by simp[r,seedSlot]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=choose_sections l₀.e r targets hp
 let g:R:= ∏i∈s,Koala29.Sections.factor (l₀.e (.inl (j i))) (c i)
 have gj:wt (jetF slots) g=131:=by
  unfold g
  rw[weights _ (jetF_add slots),weight_jet hA r,rx,rx,rx];rfl
 have gi:wt (idxF slots) g=43:=by
  unfold g
  rw[weights _ (idxF_add slots),weight_idx hA r,rx,rx];rfl
 have gs (i:ι):wt (seedF slots (o (.inl i))) g =
   if CapA (o (.inl i))+1=3120000 then 4643 else 412:=by
  unfold g
  rw[weights _ (seedF_add slots _),weight_seed hA r i]
  exact rs i
 let V:=fun k:ℕ=>discount (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else localMass (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change localMass (V 672)=0
   rw[hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl h
 right
 have hL:L k≤localMass (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=localMass (V (k+1)):=by simp[L]
 have hM:0<localMass (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold localMass
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.box_scaled hhlim hg gj gi gs hbox hk.le
 letI:=(box_good slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 let _:LinearOrder τ:=LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex l₀.card hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(if CapA (o (.inl i))+1=3120000 then 4643 else 412)≤b*(CapA (o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (discount (V k) g) +
    b*(∏i,(gone o CapA i+1))*d (l₀.n+1):=by
  have hab:=Koala29.Sections.balanced l₀.u (rest o CapA) s j
   (fun i=>algebraMap Ω Fν (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=paddedBox l₀.u Fν (rest o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
 have dh:=discountAB 69200 103 (by decide) (by decide)
  (by intro i;rcases hhlim (o (.inl i)) with hi|hi<;>rw[hi]<;>decide)
 have hnext:discount (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (discount (V k) g) +
  103*(∏i,(gone o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (V k))
   (l₀.n+2) (localMass (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.clock_exposed o hlim p dh
 refine⟨g^k,V k,d,?_,p,pow_ne_zero k hg,rfl,?_,?_⟩
 · rw[hN]
   exact hL.trans step
 · exact fun i hi z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 rw[hlim]
 exact hfit
end Lens
local instance liveInf:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{p:Projection}
local notation "ClkA" => Atlas71.Physical.Revised.limits
lemma Projection.ClockSites.layer(d:p.ClockSites N C z s δ b)
  (hQ:Q≤d.paid){j:ℕ}{level x:ℚ}
  (hbox:N.V j≤boxSpace slots Ω 88021 28892 ClkA)
  (hrank:x≤Lens.localMass (N.V j))
  (hj:j≤N.T)(he:(j:ℚ)/unitC C=level)(hu:z<level):
  ClockSlices x (level-z) s δ b Q:=by
 let targets:=d.U.image (fun i=>(p.image (d.M i)).comap p.π)
 have hprime:∀J∈targets,J.IsPrime:=by
  intro J hJ
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hJ
  exact(d.site i hi level).prime.comap _
 obtain⟨L,h₀,h₁,hst⟩:=p.lens.capture ⟨p.o,p.h,rfl⟩ (N:=N) (j₀:=j)
  hbox hrank targets hprime
 refine⟨L,h₀,h₁,fun k hk=> ?_⟩
 rcases hst k hk with drop|⟨g,V,a,hl,ha,hg,hsub,hout,hfit⟩
 · exact .inl drop
 refine .inr ⟨ratio a 1,ratio a 2,ratio a 3,?_,?_⟩
 · change L k≤L (k+1)+((4:ℕ):ℚ)*(103/69200)*ratio a 3 at hl
   simpa only[Nat.cast_ofNat] using hl
 have hc:LayerData fourSlots (rest p.o ClkA)
   (liftSystem (Generic 1) p.π V) 4 (Lens.localMass V) a:=ha
 have hh:ClockStep (level-z) s δ b d.paid (1-(k:ℚ)/672)
   (ratio a 1) (ratio a 2) (ratio a 3):=by
  refine d.clock.child_discount_clock (L:=fun i=>p.image (d.M i))
   (q:=d.q) (k:=d.k) (ℓ:=d.ℓ) hj hc he hu d.gap d.pos d.wide d.base
   d.anti ?_ d.small d.nonneg d.capped hg hsub.le ?_ ?_ ?_ hfit
  · intro i hi
    rw[hc.volume]
    exact d.site i hi _
  · intro i hi
    exact hout _ (Finset.mem_image_of_mem _ hi)
  · have hkk:(k:ℚ)<672:=by exact_mod_cast hk
    linarith only[hkk]
  · exact sub_le_self _ (by positivity)
 obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
 have hs:=d.gap
 have hp:=d.pos
 have ht:=sub_pos.mpr hu
 refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
 gcongr
end Iris71.Geo
end
end
section
set_option linter.all false
set_option Elab.async false
namespace Iris71.Certificate.Tangent
section
variable{x y r R a T L X₀ U m k g α β:ℚ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
theorem pair(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]
theorem four{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (pair x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (pair (x+y) (2*z)) 2
 linarith only[h₁,h₂]
theorem five{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]
theorem support(n:ℕ)(hn:n=2∨n=3)
  (hx:0<x)(hy:0≤y)(hr:0≤r)
  (hX:0<X₀)(hU:0<U)(hm:0≤ m)
  (hroot:X₀*U*m^n≤R)(hvol:R≤x*y*(r/x)^n):
  (n+2:ℚ)*m≤ m*x/X₀+m*y/U+n*(r/x):=by
 have h:=hroot.trans hvol
 have hp:m^(n+2)≤(m*x/X₀)*(m*y/U)*(r/x)^n:=by
  calc
   _=m^2/(X₀*U)*(X₀*U*m^n):=by rw[pow_add];field_simp
   _≤ m^2/(X₀*U)*(x*y*(r/x)^n):=mul_le_mul_of_nonneg_left h (by positivity)
   _=_:=by ring
 rcases hn with rfl|rfl
 · norm_num at hp ⊢
   have h₁:=four (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
   apply le_of_pow_le_pow_left₀ (by decide:(4:ℕ)≠0) (by positivity)
   linarith only[hp,h₁]
 · norm_num at hp ⊢
   have h₁:=five (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
   apply le_of_pow_le_pow_left₀ (by decide:(5:ℕ)≠0) (by positivity)
   linarith only[hp,h₁]
theorem plane(n:ℕ)(hn:n=2∨n=3)
  (hx:0<x)(hy:0≤y)(hr:0≤r)
  (hX:0<X₀)(hU:0<U)(hm:0≤ m)
  (hroot:X₀*U*m^n≤R)(hvol:R≤x*y*(r/x)^n)
  (hT:0<T)(hk:0<k)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r))
  (hα:(n:ℚ)*motionSlope a T k+T*m/X₀≤2*n*k*α)
  (hβ:T*m/U≤2*n*k*β):
  2*n*k*(L-a)+(n+2:ℚ)*T*m≤2*n*k*(α*x+β*y):=by
 have h₁:=support n hn hx hy hr hX hU hm hroot hvol
 have h₂:=motion_tangent hT hk.le hx hcost
 simp only[div_eq_mul_inv] at h₁ h₂ hα hβ
 linarith only[mul_le_mul_of_nonneg_left h₁ hT.le,
  mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
  mul_le_mul_of_nonneg_right hα hx.le,mul_le_mul_of_nonneg_right hβ hy]
def capThree(α β g:ℚ):=
 min (α+β) (min (4*g*β+max 0 (α-3*β)) ((4*g*α+max 0 (3*β-α))/3))
def capFour(α β g:ℚ):=
 β+α*g+max 0 (α-4*β)*min (1-g) (1/4)
lemma mul_step{c z:ℚ}(hz:0≤z)(hz':z≤1):c*z≤ max 0 c:=
 calc
  _≤ max 0 c*z:=mul_le_mul_of_nonneg_right (le_max_right _ _) hz
  _≤ max 0 c:=mul_le_of_le_one_right (le_max_left ..) hz'
theorem three_le(hx:0≤x)(hx':x≤1)(hy:0≤y)(hy':y≤1)
  (ha:0≤α)(hb:0≤β)(h:3*x+y≤4*g):α*x+β*y≤capThree α β g:=by
 refine le_min (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')) (le_min ?_ ?_)
 · linarith only[mul_le_mul_of_nonneg_left h hb,mul_step (c:=α-3*β) hx hx']
 · linarith only[mul_le_mul_of_nonneg_left h ha,mul_step (c:=3*β-α) hy hy']
theorem four_le(hx:x≤1)(hy:0≤y)(hy':y≤1)(hg:g≤1)
  (ha:0≤α)(hb:0≤β)(h:4*x+y≤1+4*g):α*x+β*y≤capFour α β g:=by
 unfold capFour
 rcases le_total x g with h₀|h₀
 · have he:=mul_nonneg (le_max_left 0 (α-4*β)) (le_min (sub_nonneg.mpr hg) (by norm_num:(0:ℚ)≤1/4))
   linarith only[mul_le_mul_of_nonneg_left h₀ ha,mul_le_of_le_one_right hb hy',he]
 · have he:=mul_le_mul (le_max_right 0 (α-4*β))
    (show x-g≤ min (1-g) (1/4) from le_min (by linarith) (by linarith))
    (sub_nonneg.mpr h₀) (le_max_left ..)
   linarith only[mul_le_mul_of_nonneg_left h hb,he]
end
section
variable{x y r R a T L X₀ U m k g α β v z:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
/-- One rational supporting plane for either dimension. No inverse radicals are evaluated in Lean. -/
structure Face(n:ℕ) (ρ a T g L X₀ U m k α β:ℚ):Prop where
 dim:n=2∨n=3
 low:0<X₀
 high:0<U
 nonneg:0≤ m
 radius:X₀*U*m^n≤ρ
 scale:0<k
 left:0≤α
 right:0≤β
 slope:(n:ℚ)*motionSlope a T k+T*m/X₀≤2*n*k*α
 price:T*m/U≤2*n*k*β
 pay:2*n*k*(a+(if n=2 then capThree α β g else capFour α β g)-L)≤(n+2:ℚ)*T*m
variable{n:ℕ}{ρ:ℚ}
theorem Face.sound(f:Face n ρ a T g L X₀ U m k α β)
  (hx:0<x)(hy:0≤y)(hr:0≤r)(hT:0<T)
  (hvol:ρ≤x*y*(r/x)^n)
  (hc:α*x+β*y≤ if n=2 then capThree α β g else capFour α β g)
  (hcost:(max 0 (v-a*(1-x)))^2≤T^2*(x^2-r)):
  v≤L:=by
 have hn:0<(n:ℚ):=by rcases f.dim with he|he<;>norm_num[he]
 have hk:=f.scale
 have h:=plane n f.dim hx hy hr f.low f.high f.nonneg f.radius hvol hT hk hcost f.slope f.price
 have hp:(0:ℚ)<2*n*k:=by positivity
 apply le_of_mul_le_mul_left _ hp
 linarith only[h,f.pay,mul_le_mul_of_nonneg_left hc hp.le]
theorem Face.base{P:Residual4 R}{V:Residual3 R}
  (f:Face 2 ρ a T g L X₀ U m k α β)
  (hR:0<R)(hρ:ρ≤R)(hT:0<T)(hg:P.r₁≤g)
  (hc:R≤ min 1 (4*P.r₁-3*V.r₁)*V.r₃)
  (hcost:(max 0 (v-a*(1-V.r₁)))^2≤T^2*(V.r₁^2-V.r₂)):
  v≤L:=by
 let y:=min 1 (4*P.r₁-3*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR.trans_le hc) (V.pos₃ hR).le
 have hh:3*V.r₁+y≤4*g:=by
  linarith only[hg,show y≤4*P.r₁-3*V.r₁ from min_le_right ..]
 have hx:=V.pos₁ hR
 refine f.sound hx hy.le (V.pos₂ hR).le hT ?_
  (three_le hx.le V.bound hy.le (min_le_left ..) f.left f.right hh) hcost
 calc
  _≤y*V.r₃:=hρ.trans hc
  _≤V.r₁*y*(V.r₂/V.r₁)^2:=by
   field_simp
   linarith only[V.hodge₂]
theorem Face.other{P V:Residual4 R}
  (f:Face 3 ρ a T g L X₀ U m k α β)
  (hR:0<R)(hρ:ρ≤R)(hT:0<T)(hg:P.r₁≤g)(hg':g≤1)
  (hc:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (hcost:(max 0 (v-a*(1-V.r₁)))^2≤T^2*(V.r₁^2-V.r₂)):
  v≤L:=by
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR.trans_le hc) (hR.le.trans V.rank₄)
 have hh:4*V.r₁+y≤1+4*g:=by
  linarith only[hg,show y≤1+4*P.r₁-4*V.r₁ from min_le_right ..]
 have hx:=V.toResidual3.pos₁ hR
 have hr:=V.toResidual3.pos₂ hR
 have hz:=V.toResidual3.pos₃ hR
 refine f.sound hx hy.le hr.le hT ?_
  (four_le V.bound hy.le (min_le_left ..) hg' f.left f.right hh) hcost
 have hv:V.r₁^2*V.r₄≤V.r₂^3:=by
  apply le_of_mul_le_mul_left _ hr
  calc
   _=V.r₁^2*(V.r₂*V.r₄):=by ring
   _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
   _=(V.r₁*V.r₃)^2:=by ring
   _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg hx.le hz.le) V.hodge₂ _
   _=_:=by ring
 calc
  _≤y*V.r₄:=hρ.trans hc
  _≤V.r₁*y*(V.r₂/V.r₁)^3:=by
   field_simp
   linarith only[hv]
end
end Iris71.Certificate.Tangent
noncomputable section
namespace Iris71.Geo.Lens
set_option autoImplicit false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open MvPolynomial (degreeOf pderiv rename)
open Iris71.Geo.Transverse
set_option maxHeartbeats 2100000
theorem flight_thin:baseProjection.Thin:=by
 intro f i
 change intrinsic _≤1*intrinsic _+2*(intrinsic f-1*intrinsic f)
 simp
theorem project_thin(p:Projection):p.lens.Thin:=by
 intro f i
 let j:=p.o (.inl 0)
 let C₀:ℚ:=4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1)
 have hd:(wt (seedF slots j) (minor f (pderiv i f)):ℚ)≤2*(wt (seedF slots j) f:ℚ):=
  by exact_mod_cast minorSeed f i j
 have hs:0<C₀:=by unfold C₀;positivity
 change p.rate _≤3/4*intrinsic _+2*(p.rate f-3/4*intrinsic f)
 unfold Projection.rate
 rw[add_sub_cancel_left]
 apply add_le_add_right
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ hs.le
 linarith only[hd]
end Iris71.Geo.Lens
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:Layers (value M)}
variable{z s:ℚ}{pool:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{fees:ℕ→ℕ→ Prop}
variable{F:Motion}
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
theorem WindowSurvey.inside(u:WindowSurvey N G C E rows)(a:ℕ):
  N.V a≤boxSpace slots Ω 88021 28892 Atlas71.Physical.limits:=by
 intro f hf
 obtain⟨ha,hb,hc⟩:=(box_mem slots).mp (u.box a hf)
 refine(box_mem slots).mpr ⟨ha,hb,fun n=>(hc n).trans ?_⟩
 fin_cases n<;>decide
/-- The zero ideal is reserved for the unassigned part of the count. -/
structure Register(N:Net Ω (Fin 5)) (C:ℕ) (E:ℚ) (i:Bin)
  (pool:Finset (Ideal R))(b:Ideal R→Bool)(r:Ideal R→Entry):Prop where
 time:∀P∈pool,value 215000≤(r P).t
 stop:∀P∈pool,(r P).t≤value i.stop
 samples:∀P∈pool,0≤(r P).N
 idle:∀P∈pool,P= ⊥ → (r P).family= .base∧(r P).H=0∧(r P).J=0
 parent:∀P∈pool,P≠ ⊥ → Parent P (b P)
 start:∀P∈pool,P≠ ⊥ → Early N C P (value 215000) (value i.gap) (r P).t
 jet:∀P∈pool,P≠ ⊥ → (r P).G=multiplier (b P) E*degreeG P
 first:∀P∈pool,P≠ ⊥ → (r P).H=firstProjection.actual E (b P) P
 second:∀P∈pool,P≠ ⊥ → (r P).J=secondProjection.actual E (b P) P
namespace Register
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{l₀:Lens τ ι ν}
theorem tight(reg:Register N C E i pool b r)(ss:WindowSurvey N G C E rows)
  (thin:l₀.Thin)(minY:l₀.coeff*3≤F.Y)(hc:l₀.Compatible F E)
  (hz:Lens.Invoices F pool id (fun P=>(r P).N))
  (w:Entry→ℚ)
  (reb:l₀.Rebates F pool id (fun P=>w (r P)))
  (ha:∀P∈pool,w (r P)≠0→ P≠ ⊥ ∧ w (r P)=l₀.bill E (b P) P ∧
   l₀.Screen F P∧F.f*w (r P)≤(r P).N):
  l₀.TightSource N C F rows pool (fun P=>w (r P)) (fun P=>(r P).t) (fun P=>(r P).N):=by
 apply l₀.source_tight (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
 · intro P hp
   by_cases hw:w (r P)=0
   · exact hw.ge
   obtain⟨hn,he,_⟩:=ha P hp hw
   rw[he]
   exact l₀.nn ss.scale.large (reg.parent P hp hn)
 · intro P hp
   exact(Dual.val_nn _).trans (reg.time P hp)
 · intro P hp
   by_cases hw:w (r P)=0
   · rw[hw,mul_zero]
     exact reg.samples P hp
   exact(ha P hp hw).2.2.2
 · exact fun _ _ _ _ _ _ h=>h
 intro P hp hw
 obtain⟨hn,he,hs,_⟩:=ha P hp hw
 exact⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩
theorem outer(reg:Register N C E i pool b r)(ss:WindowSurvey N G C E rows)
  (hp:i.check=true)(p:Projection)(w:Entry→ℚ)
  (hF:Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
  (ha:∀P∈pool,P≠ ⊥ → w (r P)=p.actual E (b P) P)
  (hz:∀P∈pool,P= ⊥ → w (r P)=0):
  CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
   (fun P=>w (r P)) (fun P=>(r P).t):=by
 let U:=pool.filter (· ≠ ⊥)
 have hv (P) (h:P∈U):=mem_filter.mp h
 have hc:=p.coarse (U₀:=U) (M:=id) (f:=b) (t:=fun P=>(r P).t) ss.weights ss.scale
  (Dual.val_nn 215000) (clock_range hp).1 hF (fun _ _ _ _ h=>h)
  (fun P h=>reg.parent P (hv P h).1 (hv P h).2)
  (fun P h=>reg.start P (hv P h).1 (hv P h).2)
  (fun P h=>reg.time P (hv P h).1)
 refine extend_coarse hc (fun P h=>(ha P (hv P h).1 (hv P h).2).symm) ?_ ?_
 · intro P h hn
   exact hz P h (by by_contra h₀;exact hn (mem_filter.mpr ⟨h,h₀⟩))
 intro P h
 by_cases he:P= ⊥
 · exact(hz P h he).ge
 rw[ha P h he]
 exact p.actual_nn ss.scale.large (reg.parent P h he)
end Register
end Iris71.Geo
end
namespace Iris71
namespace Motion
open Finset
structure Timed(F:Motion) (cut:ℚ) (mode:ℕ) {m:ℚ}
  (L:Layers m){ι:Type}(I:Finset ι)(w t n:ι→ℚ)(z s c b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤w i
 time:∀i∈I,0≤t i
 price:∀i∈I,F.f*w i≤n i
 layer:∀J⊆I,0<(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
  ∃(P:Residual4 (L.R i)) (U:Residual3 (L.R i)),
   (z<L.level i→ P.atClock (L.level i-z) s c b Q) ∧
   Alignment P mode U ∧
   F.SharpLayer ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)
 sectionAt:∀{W a T:ℚ} {J:Finset ι},SharpRate F cut W a T →
  J⊆I→ W≤(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
   SectionAt ((if mode=3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T
 clockAt:0<Q→ ∀i<L.n,0<L.R i→z<L.level i →
  ClockSlices (L.R i) (L.level i-z) s c b Q
 jointAt:mode=3→ ∀{W a T:ℚ} {J:Finset ι},SharpRate F cut W a T →
  J⊆I→ W≤(∑i∈J,w i)→0<Q →
  ∀i<L.n,0<L.R i→z<L.level i →
   JointSlices (L.R i) (L.level i-z) s c b Q (L.level i) (mean J w t) a T
end Motion
end Iris71
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance tightBothInf:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:Motion}
theorem WindowSurvey.massWitness(ss:WindowSurvey N G C E tab):
  ∀i<tab.n,0<tab.R i→ ∃j:ℕ,j≤N.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i≤Lens.localMass (N.V j):=by
 intro i hi hR
 obtain⟨j,he,hr⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.layer i hi hR
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 exact⟨j,hjk.symm ▸ hk,he,hr⟩
variable{δ:ℚ}
theorem WindowSurvey.clockSlices(ss:WindowSurvey N G C E tab)
  (h:EitherPane N C tab z s δ b Q)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  ClockSlices (tab.R i) (tab.level i-z) s δ b Q:=by
 obtain⟨j,hj,he,hrank⟩:=ss.massWitness i hi hR
 rcases h with h|h
 · obtain⟨d,hpay⟩:=h.real hQ
   exact d.layer hpay (ss.box j) hrank hj he hu
 obtain⟨d,hpay⟩:=h.real hQ
 exact d.layer hpay (ss.box j) hrank hj he hu
theorem WindowSurvey.jointSlices(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:baseProjection.TightSource N C F tab I w t n)
  {W a T:ℚ}{J:Finset κ}
  (rate:SharpRate F (baseProjection.cutoff F) W a T)
  (hJ:J⊆I)(hw:W≤ ∑i∈J,w i)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  JointSlices (tab.R i) (tab.level i-z) s c b Q (tab.level i) (mean J w t) a T:=by
 obtain⟨j,hj,he,hrank⟩:=ss.massWitness i hi hR
 have mov:=h.witness rate hJ hw j hj
 rw[←he] at hu ⊢
 rcases hp with hp|hp
 · obtain⟨d,hpay⟩:=hp.real hQ
   exact Lens.joint_capture firstProjection (.inl rfl) d hpay (ss.box j) hrank hj hu mov
 obtain⟨d,hpay⟩:=hp.real hQ
 exact Lens.joint_capture secondProjection (.inr rfl) d hpay (ss.box j) hrank hj hu mov
theorem WindowSurvey.tightBase(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:baseProjection.TightSource N C F tab I w t n):
  F.Timed (baseProjection.cutoff F) 3 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_,h.sectioned
  ⟨orderBoth,alignBoth,rfl⟩ ss.box ss.massWitness,ss.clockSlices hp,?_⟩
 swap
 · intro _ W a T J rate hJ hw hQ i hi hR hu
   exact ss.jointSlices hp h rate hJ hw hQ i hi hR hu
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.synchronized hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.otherSynchronized hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
theorem WindowSurvey.tightLeft(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:firstProjection.lens.TightSource N C F tab I w t n):
  F.Timed (firstProjection.lens.cutoff F) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_,h.sectioned
  ⟨orderS,alignS,rfl⟩ ss.box ss.massWitness,ss.clockSlices hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,hj,he,u⟩:=ss.left.layer i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.same u.four,
    h.layer J hJ hpos i hi hR j d hj he u⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.oppositeSynchronized hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
end Iris71.Geo
end
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable{ι:Type}{F:Motion}{mode n:ℕ}{m t₀ s δ b Q cut:ℚ}
variable{L:Layers m}{I:Finset ι}{weight t N:ι→ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
variable{W a T g ρ z X₀ U m₀ k α β:ℚ}
/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Timed.stop(h:F.Timed cut mode L I weight t N t₀ s δ b Q)
  (rate:SharpRate F cut W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  {i:ℕ}(hi:i<L.n)(hR:0<L.R i)(hρ:ρ≤L.R i)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(cap:∀P:Residual4 (L.R i),
   (t₀<L.level i→ P.atClock (L.level i-t₀) s δ b Q) →
   z<L.level i-mean J weight t→ P.r₁≤g)
  (f:Face n ρ a T g z X₀ U m₀ k α β):
  L.level i≤ mean J weight t+z:=by
 obtain⟨P,V,hp,hlink,hfix⟩:=h.layer J hJ (rate.weight.trans_le hw) i hi hR
 have hc:=hfix.moving rate (fun j hj=>h.nonneg j (hJ hj)) hw
  (fun j hj=>h.price j (hJ hj))
 by_contra! hz
 have h₀:=cap P hp (by linarith only[hz])
 suffices L.level i-mean J weight t≤z by linarith only[this,hz]
 subst n
 cases hlink with
 | base V hv=>exact Face.base f hR hρ rate.scale h₀ hv hc
 | left=>exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
 | right V hv=>exact Face.other f hR hρ rate.scale h₀ hg hv hc
end
section
variable{W a T g ρ z X₀ U m₀ k α β v:ℚ}
def StrictCap(t₀ s δ b Q ρ v g:ℚ):Prop:=
 ∀{R w:ℚ},ρ<R→v<w→ ∀P:Residual4 R,
  (t₀<w→ P.atClock (w-t₀) s δ b Q)→ P.r₁≤g
theorem cap_strict_one:StrictCap t₀ s δ b Q ρ v 1:=fun _ _ P _=>P.bound
theorem Timed.width(h:F.Timed cut mode L I weight t N t₀ s δ b Q)
  (rate:SharpRate F cut W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  (ht:mean J weight t≤z)(hρ:0≤ρ)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(hv:0≤v)(cap:StrictCap t₀ s δ b Q ρ v g)
  (f:Face n ρ a T g (v-z) X₀ U m₀ k α β):
  L.Width ρ v:=by
 refine⟨hv,?_⟩
 intro i hi hr
 by_contra! hh
 have hc:=h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
  (fun P hp _=>cap hr hh P hp) f
 linarith
def StrictRoute(n:ℕ)(t₀ s δ b Q ρ a T z v:ℚ):Prop:=
 0≤v∧ ∃g X₀ U m₀ k α β,g≤(1:ℚ)∧StrictCap t₀ s δ b Q ρ v g ∧
  Face n ρ a T g (v-z) X₀ U m₀ k α β
theorem Timed.average(h:F.Timed cut mode L I weight t N t₀ s δ b Q)
  (rate:SharpRate F cut W a T)(hn:n=if mode=3 then 2 else 3)
  {D:ℕ}(hd:0<D)(x:ℕ→ℚ)
  (paths:∀j<D,L.Width (strip D j) (x j)∨StrictRoute n t₀ s δ b Q (strip D j) a T z (x j))
  (budget: ∑j∈range D,x j<(D:ℚ)*m):
  AtMass I weight t W z:=by
 intro J hJ _ hw
 by_contra! hh
 apply not_le_of_gt budget
 apply L.integrate hd
 intro j hj
 rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
 · exact hw'
 exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end
end Iris71.Motion
noncomputable section
namespace Iris71.Certificate.Interval
set_option autoImplicit false
open Iris71.Geo
set_option maxHeartbeats 1800000
structure Terms(E:ℚ) where
 g:Motion
 h:Motion
 gl:DualRate
 hl:DualRate
 gc:baseProjection.Compatible g E
 hc:firstProjection.lens.Compatible h E
 gm:baseProjection.coeff*3≤g.Y
 hm:firstProjection.lens.coeff*3≤h.Y
 limits:h.L=g.L
 amount:h.A=g.A
 gv:gl.Valid g 100000000 (baseProjection.cutoff g)
 hv:hl.Valid h 100000000 (firstProjection.lens.cutoff h)
def bill0:Terms (15959/1000) where
 g:=mg0
 h:=mh0
 gl:=dg0
 hl:=dh0
 gc:=by constructor<;>norm_num[mg0,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mh0,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mg0]
 hm:=by norm_num[Projection.lens,mh0]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okg0 using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mg0]
 hv:=by
  convert okh0 using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mh0]
def bill1:Terms (16374/1000) where
 g:=mg1
 h:=mh1
 gl:=dg1
 hl:=dh1
 gc:=by constructor<;>norm_num[mg1,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mh1,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mg1]
 hm:=by norm_num[Projection.lens,mh1]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okg1 using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mg1]
 hv:=by
  convert okh1 using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mh1]
def bill2:Terms (17484/1000) where
 g:=mg2
 h:=mh2
 gl:=dg2
 hl:=dh2
 gc:=by constructor<;>norm_num[mg2,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mh2,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mg2]
 hm:=by norm_num[Projection.lens,mh2]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okg2 using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mg2]
 hv:=by
  convert okh2 using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mh2]
def bill3:Terms (16095/1000) where
 g:=mg3
 h:=mh3
 gl:=dg3
 hl:=dh3
 gc:=by constructor<;>norm_num[mg3,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mh3,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mg3]
 hm:=by norm_num[Projection.lens,mh3]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okg3 using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mg3]
 hv:=by
  convert okh3 using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mh3]
def bill4:Terms (10751/1000) where
 g:=mg4
 h:=mh4
 gl:=dg4
 hl:=dh4
 gc:=by constructor<;>norm_num[mg4,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mh4,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mg4]
 hm:=by norm_num[Projection.lens,mh4]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okg4 using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mg4]
 hv:=by
  convert okh4 using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mh4]
end Iris71.Certificate.Interval
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
section
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:Layers (value M)}
variable{pool:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{fees:ℕ→ℕ→ Prop}
variable{a:Certificate.Interval.Terms E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
structure Screening{E:ℚ} (a:Certificate.Interval.Terms E)
  (pool:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 invoices:Lens.Invoices a.g pool id (fun P=>(r P).N)
 base:∀P∈pool,(r P).g≠0 →
  baseProjection.Screen a.g P∧a.g.f*(r P).g≤(r P).N
 projected:∀P∈pool,(r P).h≠0 →
  firstProjection.lens.Screen a.h P∧a.h.f*(r P).h≤(r P).N
structure FourSources{E:ℚ} (a:Certificate.Interval.Terms E) (N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ}
  (rows:Layers (value M))(i:Bin)(pool:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 g:baseProjection.TightSource N C a.g rows pool (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
 h:firstProjection.lens.TightSource N C a.h rows pool (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
 B:CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
  (fun P=>(r P).H) (fun P=>(r P).t)
 J:CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
  (fun P=>(r P).J) (fun P=>(r P).t)
 jet:a.g.Timed (baseProjection.cutoff a.g) 3 rows pool (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
 plane:a.h.Timed (firstProjection.lens.cutoff a.h) 5 rows pool (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
theorem Register.sources(reg:Register N C E i pool b r)(ss:WindowSurvey N G C E rows)
  (loc:Located N C rows fees l i j)(bill:Screening a pool r)
  (sg:baseProjection.Rebates a.g pool id (fun P=>(r P).g))
  (sh:firstProjection.lens.Rebates a.h pool id (fun P=>(r P).h)):
  FourSources a N C rows i pool r:=by
 have hg:=reg.tight ss Lens.flight_thin a.gm a.gc bill.invoices Entry.g sg (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.g,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,bill.base P hp hw⟩
  unfold Entry.g at hw ⊢
  split_ifs at hw ⊢
  · exact reg.jet P hp hn
  contradiction)
 have inv:Lens.Invoices a.h pool id (fun P=>(r P).N):=by
  intro F hf hu hs hcost I hI hi
  rw[a.amount]
  rw[a.limits] at hcost
  exact bill.invoices F hf hu hs hcost I hI hi
 have hh:=reg.tight ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h sh (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.h,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,bill.projected P hp hw⟩
  unfold Entry.h at hw ⊢
  split_ifs at hw ⊢
  · exact reg.first P hp hn
  contradiction)
 exact⟨hg,hh,reg.outer ss loc.valid firstProjection Entry.H ss.left reg.first
  (fun P hp he=>(reg.idle P hp he).2.1),
  reg.outer ss loc.valid secondProjection Entry.J ss.right reg.second
   (fun P hp he=>(reg.idle P hp he).2.2),
  ss.tightBase loc.lower hg,ss.tightLeft loc.lower hh⟩
end
section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
local instance tagShadowInf:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f F:R}{r:ℚ}{d:ℕ→ℕ}
/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def tagLoss(f:R):ℚ:=
 3/4*(staticFee slots f/spaceVolume)+(wt (seedF slots 1) f:ℚ)*88024/(4*276800)
theorem tagLoss_nn(f:R):0≤tagLoss f:=
 add_nonneg (mul_nonneg (by norm_num) (div_nonneg (area_pos _ _) (by norm_num[spaceVolume])))
  (by positivity)
theorem tagLoss_mul(hc:c≠0)(hf:f≠0):
  tagLoss (c*f)=tagLoss c+tagLoss f:=by
 simp only[tagLoss,staticFee,area_formula,wt,
  sup_weight_mul_field _ (jetF_add slots) hc hf,
  sup_weight_mul_field _ (idxF_add slots) hc hf,
  sup_weight_mul_field _ (seedF_add slots 1) hc hf,Nat.cast_add]
 ring
theorem tagLoss_pow(hc:c≠0)(n:ℕ):tagLoss (c^n)=n*tagLoss c:=by
 unfold tagLoss staticFee
 rw[area_formula,area_formula,wt_pow (jetF_add slots) hc,wt_pow (idxF_add slots) hc,
  wt_pow (seedF_add slots 1) hc]
 push_cast
 ring
theorem tagLoss_max(hf:f∈boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits):
  tagLoss f≤88024-(3/4*(jetArea 3 3/spaceVolume)+88024/(4*276800)):=by
 obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
 have h₁':(wt (jetF slots) f:ℚ)≤88021:=by exact_mod_cast h₁
 have h₂':(wt (idxF slots) f:ℚ)≤28892:=by exact_mod_cast h₂
 have h₃':(wt (seedF slots 1) f:ℚ)≤276799:=
  by exact_mod_cast (show wt (seedF slots 1) f≤276799 from h₃ 1)
 norm_num[tagLoss,staticFee,area_formula,spaceVolume]
 linarith only[h₁',h₂',h₃']
theorem tagLoss_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d):
  ratio d 1*88024=tagLoss f +
   (3/4*(jetArea 3 3/spaceVolume)+88024/(4*276800)):=by
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₄:=unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
 have he:d 0=spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS Atlas71.Physical.Revised.limits 0=276799:=rfl
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₄
 rw[mul_div_right_comm] at ht₄
 unfold ratio
 rw[ht₄]
 simp only[tagLoss,staticFee,area_formula,Nat.cast_add]
 push_cast
 ring
theorem tag_forced_width(hv:U≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)(hF:F≠0)
  (hd:∀f∈U,F∣f)
  (p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d):
  p.four.r₁*88024+tagLoss F≤88024:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 1) (generic slotsS Ω) U= ⊥ := by simp[liftSystem,hz]
  apply p.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 have hV:=discount_ne hn hd
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hV
 let V:=discount (discount U F) c
 have hm:multiple (F*c) V=U:=by
  rw[show multiple (F*c) V=multiple F (multiple c V) from by
   apply le_antisymm
   · rintro _ ⟨g,hg,rfl⟩
     exact⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
   rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   exact⟨g,hg,mul_assoc F c g⟩]
  rw[show multiple c V=discount U F from multiple_discount _ hdiv,
   multiple_discount _ hd]
 have hsub:V≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits:=
  fun _ h=>divide_box slots hc (divide_box slots hF (hv h))
 have:=(box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hsub
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hV hdiv)).choose
 have hh:=tagLoss_width (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
  (by rw[hm];exact p)
 have hcf:F*(c*f)∈U:=hf
 have hk:=tagLoss_max (hv hcf)
 rw[tagLoss_mul hF (mul_ne_zero hc ht.1),tagLoss_mul hc ht.1] at hk
 change ratio d 1*88024+tagLoss F≤88024
 linarith only[hk,hh,tagLoss_nn c]
variable{N:Net Ω (Fin 5)}{C D:ℕ}{z k:ℚ}
local notation "unitC" => Atlas71.Physical.factor
/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def TagShadow(N:Net Ω (Fin 5))(C:ℕ)(z k:ℚ):Prop:=
 ∀{t:ℕ} {r:ℚ} {d:ℕ→ℕ},t≤N.T →
 ∀p:LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
  (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
  p.four.r₁≤1-k*((t:ℚ)/unitC C-z)
theorem tag_shadow_of_force(hc:0<C)(hd:0<D)(hk:0≤k)
  (hcost:k*D≤tagLoss F*C)
  (hb:∀t,N.V t≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hn:F≠0)(hf:∀i≤N.T, ∀j:ℕ,
   z*unitC C+(j:ℚ)*D< i→ ∀f∈N.V i,F^(j+1)∣f):
  TagShadow N C z k:=by
 intro t r d ht p
 have hC:0<(C:ℚ):=by exact_mod_cast hc
 have hD:0<(D:ℚ):=by exact_mod_cast hd
 have hcu:0<unitC C:=by unfold Atlas71.Physical.factor;positivity
 rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
 · linarith only[p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
 let y:=((t:ℚ)-z*unitC C)/D
 have hy:0<y:=div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
 obtain⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
 have hj₁:(j:ℚ)<y:=Nat.lt_ceil.mp (by rw[hj];omega)
 have hj₂:=Nat.le_ceil y
 rw[hj,Nat.cast_succ] at hj₂
 have hlt:z*unitC C+(j:ℚ)*D<t:=by
  linarith only[(lt_div_iff₀ hD).mp hj₁]
 have hh:=tag_forced_width (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
 rw[tagLoss_pow hn,Nat.cast_succ] at hh
 have hs:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
 have hs':=mul_le_mul_of_nonneg_left hcost (show 0≤(j:ℚ)+1 by positivity)
 have he:((t:ℚ)/unitC C)*unitC C=t:=div_mul_cancel₀ _ hcu.ne'
 unfold Atlas71.Physical.factor at *
 apply le_of_mul_le_mul_right _ hC
 linarith only[mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a:ℚ=>k*a) he]
open DivisorBox
open Iris71.Certificate.Corridor (Bounded)
variable{G M:ℕ}{E:ℚ}{tab:Layers (Iris71.Dual.val M)}
theorem tagLoss_min(hx:4≤wt (jetF slots) F)(hy:1≤wt (idxF slots) F)
  (hb:6≤wt (seedF slots 1) F):(304:ℚ)/100≤tagLoss F:=by
 have hx':(4:ℚ)≤wt (jetF slots) F:=by exact_mod_cast hx
 have hy':(1:ℚ)≤wt (idxF slots) F:=by exact_mod_cast hy
 have hb':(6:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast hb
 rw[tagLoss,staticFee,area_formula,spaceVolume]
 linarith only[hx',hy',hb']
/-- A divisor outside the two smaller tag classes reduces the first
    residual of the section in every subsequent layer. -/
theorem WindowSurvey.tagAlternative(ss:WindowSurvey N G C E tab)
  (b:Bounded N (z*unitC C) G C):
  TagShadow N C z (304/100) ∨
  ∀{F},Force N (z*unitC C) C F→ Slim F ∧
   (4≤wt (jetF slots) F→1≤wt (idxF slots) F→wt (seedF slots 1) F≤5):=by
 by_cases h:TagShadow N C z (304/100)
 · exact .inl h
 right
 intro F hf
 refine⟨b.moving hf,?_⟩
 intro hx hy
 by_contra! h'
 exact h (tag_shadow_of_force ss.weights.pos ss.weights.pos (by norm_num)
  (mul_le_mul_of_nonneg_right (tagLoss_min hx hy h') (Nat.cast_nonneg _)) ss.box hf.1 hf.2)
variable{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{H:Motion}
/-- The pressure witness and this shadow witness may use different
    projections, so each estimate can be applied independently. -/
theorem WindowSurvey.tightTag(ss:WindowSurvey N G C E tab)
  (hs:TagShadow N C z k)
  (h:baseProjection.TightSource N C H tab I w t n)
  {J:Finset κ}(hJ:J⊆I)(hpos:0 < ∑j∈J,w j)
  {i:ℕ}(hi:i<tab.n)(hR:0<tab.R i):
  ∃(P:Residual4 (tab.R i)) (U:Residual3 (tab.R i)),
   P.r₁≤1-k*(tab.level i-z) ∧
   Motion.Alignment P 3 U ∧
   H.SharpLayer ℕ (baseProjection.cutoff H) U.r₁ U.r₂ J w t n (tab.R i) (tab.level i):=by
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.synchronized hi hR
 have htop:=hs hj u
 rw[he] at htop
 exact⟨u.four,q.three,htop,.base q.three hc,h.layer J hJ hpos i hi hR j d hj he q⟩
end
end Iris71.Geo
end
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
def budget(n:ℕ):ℚ:=(n:ℚ)/10000000000000000
end Iris71.Certificate.Corridor.Auction
namespace Iris71.Residual4
variable{R s h u q Q x y z ρ d b D:ℚ}{P:Residual4 R}
lemma clock_short(hP:P.atClock u s d b Q)(hd:0<d)(hs:h≤ s)(hl:d≤h)
  (hb:0<b)(hu:s<u):
  P.atClock u h d b Q:=by
 have h₀:=hd.trans_le hl
 have h₁:=h₀.trans_le hs
 have h₂:=h₁.trans hu
 have h₃:=hs.trans_lt hu
 have h₄:=hl.trans h₃.le
 unfold atClock at *
 rw[min_eq_right hu.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right hu.not_ge] at hP
 rw[min_eq_right h₃.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right h₃.not_ge]
 apply le_of_mul_le_mul_right _ h₁
 have hA:=sub_nonneg.mpr P.step₂
 have hB:=sub_nonneg.mpr P.step₃
 have hC:=sub_nonneg.mpr P.step₄
 have hc:0≤(d+b)/(u+b):=by positivity
 have he:0≤b/(u+b):=by positivity
 have hm:0≤(h+b)/(u+b)*s-(s+b)/(u+b)*h:=by
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div]
  exact div_nonneg (by linarith only[mul_le_mul_of_nonneg_right hs hb.le]) (by positivity)
 unfold post at *
 linarith only[mul_le_mul_of_nonneg_right hP h₀.le,
  mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr P.bound),
  mul_nonneg hm hA,mul_nonneg hm (mul_nonneg hc hB),
  mul_nonneg hm (mul_nonneg hc (mul_nonneg he hC))]
/-- A test at the largest pre-cutoff permits the post-cutoff estimate
    at the smallest gap, without assuming continuity at the switch. -/
lemma atClock.restrict(hP:P.atClock u s d b Q)(hd:0<d)(hdD:d≤D)
  (hD:D≤h)(hs:h≤ s)(hb:0<b)(hq:0<q)(hQ:q≤Q)
  (hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ^2)(hz₁:z≤1)(hz₂:ρ≤z)
  (hx:0≤x)(hu:x<u)
  (hpre:x<s→preUpper (b/(x+b)) z ρ≤q*x^2*min x D/D):
  P.atClock u h D b Q:=by
 have h₀:=hd.trans_le hdD
 have h₁:=h₀.trans_le hD
 have h₂:=h₁.trans_le hs
 have h₃:=hx.trans_lt hu
 have hd':=hP.widen h₃ h₂ hd hb.le (hq.le.trans hQ) hdD
 rcases lt_or_ge s u with hh|hh
 · exact clock_short hd' h₀ hs hD hb hh
 unfold atClock at hd'
 rw[min_eq_left hh,ite_eq_left hh] at hd'
 have hub:0<u+b:=by positivity
 have hy:0≤b/(u+b):=by positivity
 have hy':b/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
 have hyy:b/(u+b)≤b/(x+b):=by gcongr
 have hP':=(hd'.trans (P.pre_le hρ hR hz hz₁ hy hy')).trans
   ((preUpper_mono hz₂ hyy).trans (hpre (hu.trans_le hh)))
 exfalso
 apply hP'.not_gt
 apply(div_lt_div_iff_of_pos_right h₀).mpr
 have hx':=le_min hx h₀.le
 have hu':=lt_min h₃ h₀
 calc
  _≤q*x^2*min u D:=by gcongr
  _<q*u^2*min u D:=by gcongr
  _≤Q*u^2*min u D:=by gcongr
  _=_:=by ring
end Iris71.Residual4
namespace Iris71.Certificate.Corridor.ExtraJet
section
open Residual4
set_option maxHeartbeats 2300000
structure Range where
 n:ℕ
 q:ℕ
 first:ℕ
 top:ℕ
 gap:ℕ
structure Valid(r:Range) (s d Q z:ℚ):Prop where
 count:0<r.n
 active:0<r.q
 low:215000<r.top
 good:r.top-215000≤r.first
 positive:0<d
 cap:d≤value (r.top-215000)
 price:rat 200 r.q≤Q
 prior:value r.first≤ s
 limit:s≤value r.gap
 shade:z≤value (r.gap+215100)
structure Witness where
 kind:ℕ
 x:ℕ
 p:ℕ
 y:ℕ
 t:ℕ
 u:ℕ
 v:ℕ
 b:ℕ
def before(r:Range)(w:Witness)(a i:ℕ):=
 w.x-215000<r.gap →
 clockPre r.n 100000000 (r.top-215000) 170000 r.q 200 (w.x-215000) a i
instance (r:Range) (w:Witness) (a i:ℕ):Decidable (before r w a i):=by
 unfold before;infer_instance
def Witness.test(r:Range)(m A T a:ℕ)(w:Witness)(i:ℕ):Bool:=
 decide (215000≤w.x) &&
 if w.kind=0 then
  decide (before r w a i∧w.p≤100000000∧w.p^4*r.n≤ i*100000000^4 ∧
   clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p)
 else if w.kind=4 then decide (T≤A∧m+A≤w.x)
 else
  (decide (m≤w.x) && motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i) &&
  if w.kind=3 then decide (100*100000000+304*(r.gap+215100)≤100*w.p+304*w.x)
  else decide (100000000≤w.p∨before r w a i ∧
   clockTest r.n 100000000 r.first (r.top-215000) 170000 r.q 200 (w.x-215000) w.p w.y w.t i)
variable{r:Range}{w:Witness}{s d Q z R l:ℚ}{i m A T:ℕ}
variable{root:ℕ→ℕ}{P:Residual4 R}
lemma cap(h:Valid r s d Q z)(hZ:rankTest r.n 100000000 root=true)
  (hi:i<r.n)(hR:strip r.n i<R)(hx:value w.x<l)(ht:215000≤w.x)
  (hP:value 215000<l→ P.atClock (l-value 215000) s d (value 170000) Q)
  (hc:before r w (root i) i):
  P.atClock (l-value 215000) (value r.first) (value (r.top-215000)) (value 170000) Q ∧
  (value (w.x-215000)<value r.first →
   preUpper (value 170000/(value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
   rat 200 r.q*value (w.x-215000)^2*min (value (w.x-215000)) (value (r.top-215000)) /
    value (r.top-215000)):=by
 have hS:0<(100000000:ℕ):=by decide
 have hv:=h.low
 have hd:0<r.top-215000:=by omega
 have hg:=(rat_le hS).mpr h.good
 obtain⟨hz,hz₁,hz₂⟩:=rankTest.sound h.count hS hZ hi
 have pre:value (w.x-215000)<s →
   preUpper (value 170000/(value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
   rat 200 r.q*value (w.x-215000)^2*min (value (w.x-215000)) (value (r.top-215000)) /
    value (r.top-215000):=by
  intro hlt
  have hu:w.x-215000<r.gap:=
   lt_of_not_ge fun he=>(hlt.trans_le h.limit).not_ge ((rat_le hS).mpr he)
  simpa only[rat_min_cap hS] using
   clockPre.sound hS h.count Dp hd Dp hi hz (hc hu)
 have ht':=((rat_le hS).mpr ht).trans_lt hx
 exact⟨(hP ht').restrict h.positive h.cap hg h.prior (rat_pos hS Dp)
  (rat_pos Dp h.active) h.price (strip_nonneg _ _) hR hz₂ (rat_one hS hz) hz₁
  (rat_nonneg _ _) (by rw[rat_sub ht];linarith only[hx]) pre,
  fun u=>pre (u.trans_le h.prior)⟩
lemma pure(h:Valid r s d Q z)(hZ:rankTest r.n 100000000 root=true)
  (hi:i<r.n)(hR:strip r.n i<R)(hx:value w.x<l)(ht:215000≤w.x)
  (hP:value 215000<l→ P.atClock (l-value 215000) s d (value 170000) Q)
  (hc:before r w (root i) i)(hp:w.p≤100000000)
  (hr:w.p^4*r.n≤ i*100000000^4)
  (hh:clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p):
  False:=by
 have hS:0<(100000000:ℕ):=by decide
 have h₀:=h.low
 have hd:0<r.top-215000:=by omega
 have hs:=hd.trans_le h.good
 obtain⟨hz,hz₁,hz₂⟩:=rankTest.sound h.count hS hZ hi
 obtain⟨ha,hb⟩:=cap h hZ hi hR hx ht hP hc
 have hv:ClockCheck (rat 200 r.q) (value r.first) (value (r.top-215000))
   (value 170000) (strip r.n i) (value (w.x-215000)) (value w.p) (value (root i)):=by
  refine⟨rat_nonneg _ _,pow_fraction h.count hS hr,hz₂,rat_nonneg _ _,rat_one hS hp,
   hz₁,rat_one hS hz,hb,?_⟩
  unfold value
  rw[←rat_max hS]
  exact clockPost.sound (s:=r.first) (v:=r.q) (r:=200) (b:=170000) (u:=max (w.x-215000) r.first) hS Dp Dp hp hh
 have hu:=clock_le ⟨P,ha⟩ (sub_pos.mpr (((rat_le hS).mpr ht).trans_lt hx))
  (rat_pos hS hs) (rat_pos hS hd) ((rat_le hS).mpr h.good) (rat_pos hS Dp)
  (rat_pos Dp h.active) h.price (strip_nonneg _ _) hR hv
 change l-value 215000≤rat 100000000 (w.x-215000) at hu
 rw[rat_sub ht] at hu
 unfold value at hx hu
 linarith only[hu,hx]
end
section
set_option maxHeartbeats 2600000
variable{r:Range}{w:Witness}{s d Q z R l:ℚ}{i m A T:ℕ}
variable{root:ℕ→ℕ}{P D:Residual4 R}{U V:Residual3 R}
def Move(U:Residual3 R)(l:ℚ)(m A T:ℕ):=
 (max 0 (l-value m-value A*(1-U.r₁)))^2≤(value T)^2*(U.r₁^2-U.r₂)
lemma base(hn:0<r.n)(hR:strip r.n i<R)(hx:value w.x<l)
  (hz:m≤w.x)
  (hm:motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i=true)
  (hp:P.r₁≤value w.p)(ha:Motion.Alignment P 3 U)(hc:Move U l m A T):False:=by
 cases ha with
 | base U hlink=>
  have hS:0<(100000000:ℕ):=by decide
  have hR₀:=(strip_nonneg r.n i).trans_lt hR
  let y:=min 1 (4*P.r₁-3*U.r₁)
  have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁:y≤1:=min_le_left ..
  have ha:3*U.r₁+y≤4*rat 100000000 w.p:=by
   have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
   unfold value at hp
   linarith only[hd,hp]
  have hvol:U.r₁*R≤y*U.r₂^2:=by
   calc
    U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
    _=y*(U.r₁*U.r₃):=by ring
    _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt:=motionGTest.sound (m:=l-value m) hS hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
   hy₁ ha hvol hc
  rw[rat_sub hz] at hlt
  unfold value at hlt hx
  linarith only[hlt,hx]
lemma trivial_bound(hR:0<R)(hm:Move U l m A T)(ht:T≤A):
  l≤value (m+A):=by
 have ha:0≤value A:=rat_nonneg _ _
 have hu:0<U.r₁:=U.pos₁ hR
 have hv:0≤U.r₂:=(U.pos₂ hR).le
 have hle:value T≤value A:=(rat_le (by decide:(0:ℕ)<100000000)).mpr ht
 have ht':0≤value T:=rat_nonneg _ _
 have hmax:max 0 (l-value m-value A*(1-U.r₁))≤value A*U.r₁:=by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans hm
  rw[mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' hle 2) (sq_nonneg _)
 change l≤rat 100000000 (m+A)
 rw[rat_add]
 have h:=(le_max_right _ _).trans hmax
 unfold value at h
 linarith only[h]
theorem Witness.sound(h:Valid r s d Q z)(hZ:rankTest r.n 100000000 root=true)
  (hi:i<r.n)(hR:strip r.n i<R)
  (hP:value 215000<l→ P.atClock (l-value 215000) s d (value 170000) Q)
  (hu:Motion.Alignment P 3 U)(hc:Move U l m A T)
  (hD:D.r₁≤1-(304/100)*(l-z))
  (hv:Motion.Alignment D 3 V)(hd:Move V l m A T)
  (ht:w.test r m A T (root i) i=true):l≤value w.x:=by
 have hS:0<(100000000:ℕ):=by decide
 by_contra! hx
 unfold test at ht
 obtain⟨ht,hh⟩:=(Bool.and_eq_true _ _).mp ht
 have ht':=of_decide_eq_true ht
 split at hh
 · obtain⟨hb,hp,hr,hf⟩:=of_decide_eq_true hh
   exact pure h hZ hi hR hx ht' hP hb hp hr hf
 split at hh
 · obtain⟨hb,hx'⟩:=of_decide_eq_true hh
   exact hx.not_ge ((trivial_bound ((strip_nonneg _ _).trans_lt hR) hc hb).trans ((rat_le hS).mpr hx'))
 obtain⟨hh,hj⟩:=(Bool.and_eq_true _ _).mp hh
 obtain⟨hz,hm⟩:=(Bool.and_eq_true _ _).mp hh
 have hz':=of_decide_eq_true hz
 split at hj
 · apply base h.count hR hx hz' hm _ hv hd
   have hx':=(Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true hj)
   push_cast at hx'
   have hs:=h.shade
   unfold value rat at hx hs ⊢
   push_cast at hs
   linarith only[hx',hx,hs,hD]
 apply base h.count hR hx hz' hm _ hu hc
 rcases of_decide_eq_true hj with hp|⟨hpre,ct⟩
 · exact P.bound.trans ((one_le_div (by norm_num:(0:ℚ)<(100000000:ℕ))).mpr
    (by exact_mod_cast hp))
 have h₁:=h.low
 have h₂:0<r.top-215000:=by omega
 have hg:=h.good
 have hs:=h₂.trans_le hg
 exact(clockTest.sound h₂ hg h.count rfl hs h₂ hg Dp Dp h.active ct
  (cap h hZ hi hR hx ht' hP hpre).1 h.price hR
  (by rw[rat_sub ht'];unfold value at hx;exact sub_lt_sub_right hx _)).le
end
end Iris71.Certificate.Corridor.ExtraJet
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
def S:ℕ:=100000000
def rates:DualRate:=Iris71.Certificate.Interval.dg0
structure Record where
 A:ℕ
 T:ℕ
 witnesses:ℕ→ Witness
def Record.checked(o:Record)(r:Range)(M W z:ℕ)(root:ℕ→ℕ):Bool:=
 rates.check S W o.A o.T &&
 decide (sumN r.n (fun i=>(o.witnesses i).x)<r.n*M) &&
 allN r.n (fun i=>(o.witnesses i).test r z o.A o.T (root i) i)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{o:Record}{W y:ℕ}
structure Source(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (L:Layers (value M))
  (I:Finset ι)(w t v:ι→ℚ)(s d Q z:ℚ)(F:Motion):Prop where
 origin:baseProjection.TightSource N C F L I w t v
 lower:EitherPane N C L (value 215000) s d (value 170000) Q
 tag:TagShadow N C z (304/100)
 rate:rates.Valid F S (baseProjection.cutoff F)
theorem Record.bound(sv:WindowSurvey N G C E L)(h:Valid r s d Q z)
  (src:Source N C L I w t v s d Q z F)(hZ:rankTest r.n S root=true)
  (hk:o.checked r M W y root=true):AtMass I w t (value W) (value y):=by
 intro J hJ hp hW
 by_contra! hy
 simp only[checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
 obtain⟨⟨hs,hc⟩,hd⟩:=hk
 have hs₀:0<S:=by decide
 have hr:=DualRate.check.sound hs₀ src.rate hs
 have together:=sv.tightBase src.lower src.origin
 have hw:=fun i hi=>together.nonneg i (hJ hi)
 have hprice:=fun i hi=>together.price i (hJ hi)
 have bound (j:ℕ) (hj:j<r.n):
   L.Width (strip r.n j) (value (o.witnesses j).x):=by
  refine⟨rat_nonneg _ _,?_⟩
  intro i hi hh
  have hR:=(strip_nonneg _ _).trans_lt hh
  obtain⟨P,U,hP,ha,hf⟩:=together.layer J hJ hp i hi hR
  obtain⟨D,V,hD,hb,hg⟩:=sv.tightTag src.tag src.origin hJ hp hi hR
  refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
 have hl:=L.integrate h.count bound
 have hl':=rat_lt hs₀ hc
 rw[rat_sum] at hl'
 apply hl'.not_ge
 refine le_trans ?_ hl
 unfold value rat S
 push_cast
 exact le_of_eq (by ring)
end
section
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
inductive Every(p:ℕ→ Prop):ℕ→ Prop
 | nil:Every p 0
 | step {j:ℕ} (prev:Every p j) (here:p j):Every p (j+1)
theorem Every.get{p:ℕ→ Prop}{n:ℕ}(h:Every p n)(j:ℕ)(hj:j<n):p j:=by
 induction h with
 | nil=>omega
 | @step n _ here ih=>
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
  · exact he.symm ▸ here
  · exact ih hl
structure Complete(r:Range) (M:ℕ) (root:ℕ→ℕ) (J:Rows):Prop where
 rank:rankTest r.n S root=true
 ends:J.z 0≤215000∧r.top<J.z (J.last+1)
 lines:Every (fun j=> ∃o:Record,o.checked r M (J.w j) (J.z (j+1)) root=true) (J.last+1)
def pulse(J:Rows)(U B:ℕ):Bool:=
 allN (J.last+1) fun j=>decide (J.w j*(U-J.z j)≤B)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{J:Rows}{U B:ℕ}
theorem Complete.ready(hc:Complete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:Source N C L I w t v s d Q z F):
  J.Ready S 215000 r.top I w t:=by
 refine⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide:0<S) hc.ends.2,?_⟩
 intro j hj
 obtain⟨o,ho⟩:=hc.lines.get j (Nat.lt_succ_of_le hj)
 exact Record.bound sv h src hc.rank ho
theorem Complete.moment(hc:Complete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:Source N C L I w t v s d Q z F)
  (hm:Mass I w t (value 215000) (value r.top))(hB:pulse J U B=true):
  (∑a∈I,w a*max 0 (value U-t a))≤Auction.budget B:=by
 have hb:0≤Auction.budget B:=by unfold Auction.budget;positivity
 apply Grid.moment (hc.ready sv h src) hm hb
 intro j hj
 have hx:J.w j*(U-J.z j)≤B:=
  of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
 change value (J.w j)*max 0 (value U-value (J.z j))≤Auction.budget B
 unfold value
 rcases le_total U (J.z j) with hle|hle
 · rw[max_eq_left (sub_nonpos.mpr ((rat_le (by decide:0<100000000)).mpr hle)),mul_zero]
   exact hb
 · rw[max_eq_right (sub_nonneg.mpr ((rat_le (by decide:0<100000000)).mpr hle)), ←rat_sub hle]
   have hc':=(Nat.cast_le (α:=ℚ)).mpr hx
   unfold rat Auction.budget
   push_cast at hc' ⊢
   linarith only[hc']
end
end Iris71.Certificate.Corridor.ExtraJet
end
end
