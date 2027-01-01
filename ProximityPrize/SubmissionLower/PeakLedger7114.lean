import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.FlowTileSum
import ProximityPrize.SubmissionLower.AxisBook0
import ProximityPrize.SubmissionLower.Sky105
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height nb6S weight_jet weight_idx weight_seed)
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
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height nb6S weight_jet weight_idx weight_seed)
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
section
set_option linter.all false
set_option Elab.async false
namespace Iris71.Certificate.Corridor
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
namespace Settlement
def V:ℚ:=92151602049024/682029720077824
def A:ℚ:=3120000/88024
def B:ℚ:=276800/88024
def H:ℚ:=20*A*B*V
def scale:ℚ:=1000000000000000
def p:ℚ:=2130706433
def start:ℚ:=215/100000
def mid:ℚ:=9/1000
def last:ℚ:=45/100000
def frac:ℚ:=1673/10000
structure Frame where
 mass:ℚ
 slope:ℚ
 gate:ℚ
 stop:ℚ
 upper:ℚ
def mkFrame(M E:ℕ)(i j:Bin):Frame:=
 ⟨value (M-1),E/1000,value (j.gap+215100),value i.stop,i.hi/200⟩
namespace Frame
variable(d:Frame)
def cut:=d.gate-1/1000000
def blend(x:ℚ):=frac/(d.mass-d.gate+frac*(d.gate-x))
def points:=H*d.slope^3/(last*start*mid*d.cut)/scale
def curves:=H*d.slope^2*710000000/(d.cut-last)/scale
def j:=max d.points (2*d.curves)
def coeff:=max 371882391 (6700000*d.slope)
def firstPay:=d.j*(d.mass-d.gate)/d.mass
def reserve:=max (d.coeff*H*d.slope/scale/(d.gate-d.stop))
  ((95/100-d.firstPay)*(d.mass-d.stop)/(d.mass-d.gate))
def secondPay:=d.reserve*(d.mass-d.gate)/(d.mass-d.stop)
def pay:=d.firstPay+d.secondPay
def four(b:ℚ):ℚ:=(392000*(p*b+30100)+296000000000)/scale
def trim:=max (617/1000) (max (four 5-2373/1000*d.pay) (four 4-2055/1000*d.pay))
def left:=d.upper*4*B*V*d.slope^2/(mid-start)
def right:=d.upper*4*A*V*d.slope^2/(mid-start)
def surfaces:=H*d.slope^3*d.blend start/((mid-start)*(d.cut-start))
def lines:=H*d.slope^3*d.blend last/((start-last)*(mid-last)*(d.cut-last))
def rate:=max 14175 (16/10000*(d.surfaces/p)^2*scale/p)
def extra:=max 0 (14860000000-(mid-start)*scale/(4*B*V*d.slope^2))*d.left
def irregular:=(29300000*d.right+d.rate*d.surfaces+d.extra)/scale
def fixedCharge:ℚ:=if d.slope=14875/1000 then 965/1000 else 940/1000
def bill:=d.j*d.blend 0+d.reserve*d.blend d.stop+d.trim+d.irregular+(d.fixedCharge+33/1000)
def safe(cost:ℕ):Prop:=
 0<d.slope∧d.slope≤20∧mid<d.stop∧d.stop<d.cut∧d.gate<d.mass ∧
 95/100≤d.pay∧d.left≤3160590∧d.right≤35650000 ∧
 d.surfaces≤11*p∧61/10*d.lines≤33/1000*scale ∧
 (cost:ℚ)/10000000000000000+d.bill<26494/100
instance (cost:ℕ):Decidable (d.safe cost):=by unfold safe;infer_instance
end Frame
end Settlement
end Iris71.Certificate.Corridor
namespace Iris71.Certificate.Corridor.Settlement
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
def audit(M E:ℕ)(cost:Bin→ℕ)(l:List Bin):=
 l.all fun i=>l.all fun j=>
  if i.lo=j.lo∨i.hi=j.lo then decide ((mkFrame M E i j).safe (cost i)) else true
theorem audit.safe{M E:ℕ}{cost:Bin→ℕ}{l:List Bin}
  (ok:audit M E cost l=true){i j:Bin}(hi:i∈l)(hj:j∈l)
  (adjacent:i=j∨i.hi=j.lo):
  (mkFrame M E i j).safe (cost i):=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
 have he:i.lo=j.lo∨i.hi=j.lo:=adjacent.imp (fun h=>congrArg Bin.lo h) id
 simpa only[ite_eq_left he,decide_eq_true_eq] using h
def lane:ℕ→ List Bin
 | 0=>[]
 | 1=>b1_0::lane1
 | 2=>b2_0::lane2
 | 3=>b3_0::lane3
 | 4=>b4_0::lane4
 | _=>[]
def price0(i:Bin):ℕ:=
 if i.lo=0 then 1900709614484941729 else
 if i.lo=1900 then 2168009658641072340 else
 if i.lo=3000 then 2348088376808221344 else
 if i.lo=3900 then 2474769109274653100 else
 if i.lo=4500 then 2523553097143623508 else
 if i.lo=4830 then 2536225156429050356 else
 if i.lo=5080 then 2525828433547881501 else
 if i.lo=5250 then 2528975425424893941 else
 if i.lo=5380 then 2537978417285935867 else
 if i.lo=5480 then 2527179010991181037 else
 if i.lo=5570 then 2535504213290731965 else
 if i.lo=5650 then 2541378875190387715 else
 if i.lo=5720 then 2536999002616422410 else
 if i.lo=5780 then 2540229188360534195 else
 if i.lo=5830 then 2537846459044870200 else
 if i.lo=5870 then 2540265583043564607 else
 if i.lo=5910 then 2536495532948798543 else
 if i.lo=5940 then 2539480068860953227 else
 if i.lo=5970 then 2538644362130120267 else
 if i.lo=5987 then 2538917025011845084 else
 if i.lo=6004 then 2539625695865883193 else
 if i.lo=6021 then 2541709898774819058 else
 if i.lo=6038 then 2542690319871076157 else
 if i.lo=6055 then 2543160376664974468 else
 if i.lo=6072 then 2544458793957595582 else
 if i.lo=6089 then 2545490922815341072 else
 if i.lo=6106 then 2535776277309535697 else
 if i.lo=6123 then 2536749302658292205 else
 if i.lo=6140 then 2538375293998572271 else
 if i.lo=6160 then 2540252535330562591 else
 if i.lo=6190 then 2542445057048082906 else
 if i.lo=6220 then 2542906685854269299 else
 if i.lo=6250 then 2543366398643218044 else
 if i.lo=6280 then 2542465305802457542 else
 if i.lo=6300 then 2541092694863517938 else
 if i.lo=6320 then 2542244693885320835 else
 if i.lo=6340 then 2543343713344814969 else
 if i.lo=6360 then 2542718662789393170 else
 if i.lo=6380 then 2543747434222878610 else
 if i.lo=6400 then 2543615490662789342 else
 if i.lo=6420 then 2544515802008730100 else
 if i.lo=6440 then 2544549120216460983 else
 if i.lo=6460 then 2544873746549516054 else
 if i.lo=6480 then 2545171479492927022 else
 if i.lo=6500 then 2539513336338939446 else
 if i.lo=6520 then 2540331708791365913 else
 if i.lo=6545 then 2539365769773241971 else
 if i.lo=6570 then 2535900137478704832 else
 if i.lo=6600 then 2534656616180969696 else
 if i.lo=6630 then 2532401925997209347 else
 if i.lo=6660 then 2522038118514146323 else
 if i.lo=6700 then 2530490924737926858 else
 if i.lo=6760 then 2535007496399450179 else
 if i.lo=6820 then 2538511770858357517 else
 if i.lo=6880 then 2540654475976279180 else
 if i.lo=6920 then 2541305668315316956 else
 if i.lo=6960 then 2545048875893549552 else
 if i.lo=7000 then 2487610185011470853 else
 if i.lo=7100 then 2496479402448435613 else
 if i.lo=7250 then 2462472673897816042 else
 if i.lo=7500 then 2364225381958846645 else
 if i.lo=7800 then 1724058945992075257 else
 0
theorem audited0:audit 11912438 15959 price0 (lane 0)=true :=Kq
def price1(i:Bin):ℕ:=
 if i.lo=0 then 1909110305197872769 else
 if i.lo=2500 then 2156042963403686527 else
 if i.lo=3700 then 2310320847954496948 else
 if i.lo=4500 then 2372091339420444358 else
 if i.lo=5000 then 2403947454323119289 else
 if i.lo=5400 then 2402474646962995505 else
 if i.lo=5700 then 2405879433240781472 else
 if i.lo=6000 then 2398495011855641820 else
 if i.lo=6300 then 2397525970506952728 else
 if i.lo=6600 then 2319787218238301920 else
 if i.lo=6900 then 2245029817749626123 else
 if i.lo=7200 then 2009665261617661813 else
 if i.lo=7500 then 1481617363927935696 else
 0
theorem audited1:audit 12176043 16374 price1 (lane 1)=true :=Kq
def price2(i:Bin):ℕ:=
 if i.lo=0 then 1842627100059691351 else
 if i.lo=2500 then 2078455215687879894 else
 if i.lo=3700 then 2248651101061952839 else
 if i.lo=4500 then 2297966204331004447 else
 if i.lo=5000 then 2278185559406416464 else
 if i.lo=5400 then 2294855251742144287 else
 if i.lo=5700 then 2254719401002332061 else
 if i.lo=6000 then 2211716989204689778 else
 if i.lo=6300 then 2160905767785586607 else
 if i.lo=6600 then 1930326770017870040 else
 if i.lo=6900 then 1553420301631764880 else
 0
theorem audited2:audit 12559854 17484 price2 (lane 2)=true :=Kq
def price3(i:Bin):ℕ:=
 if i.lo=0 then 1943336112980918697 else
 if i.lo=2500 then 2189487287297946772 else
 if i.lo=3700 then 2321950490927330345 else
 if i.lo=4500 then 2397170595186930660 else
 if i.lo=5000 then 2451560019122768708 else
 if i.lo=5400 then 2430324965106989970 else
 if i.lo=5700 then 2430143891890804236 else
 if i.lo=6000 then 2436938466125136041 else
 if i.lo=6300 then 2427119539348004027 else
 if i.lo=6600 then 2362088696274946081 else
 if i.lo=6900 then 2290424131457790329 else
 if i.lo=7200 then 2171220079227773515 else
 if i.lo=7500 then 1434321727370460064 else
 0
theorem audited3:audit 12113000 16095 price3 (lane 3)=true :=Kq
def price4(_:Bin):ℕ:=2537474575885438349
theorem audited4:audit 13706000 10751 price4 (lane 4)=true :=Kq
def price(k:ℕ):Bin→ℕ:=
 match k with
 | 0=>price0
 | 1=>price1
 | 2=>price2
 | 3=>price3
 | _=>price4
end Iris71.Certificate.Corridor.Settlement
namespace Iris71.Certificate.Corridor
set_option autoImplicit false
open Finset Iris71.Dual
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Auction
def coord(j:ℕ)(r:Entry):ℚ:=match j with
 | 0=>r.g
 | 1=>r.h
 | 2=>r.H
 | _=>r.J
namespace Lot
def pay(a:Lot)(r:Entry):=coord a.slot r*max 0 (value a.stop-r.t)
def price(a:Lot):=
 a.weight*(if a.steps=0 then (a.denom+99999999)/100000000 else 100000000)
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}
def Full(a:Lot)(I:Finset ι)(r:ι→Entry):Prop:=
 (∀i∈I,0≤a.pay (r i))∧(∑i∈I,a.pay (r i))≤budget a.denom
/-- Strict rounding lets us charge at most m units, even at equality in the moment bound. -/
theorem split(ha:a.Full I r)(u:ι→ℕ)
  (h:∀i∈I,0<u i→(u i:ℚ)*budget a.denom<((a.steps:ℚ)+1)*a.pay (r i)):
  ∑i∈I,u i≤a.steps:=by
 by_contra! bad
 obtain⟨i,hi,hi'⟩:∃i∈I,0<u i:=by
  by_contra! hz
  rw[sum_eq_zero (fun j hj=>Nat.eq_zero_of_le_zero (hz j hj))] at bad
  omega
 have lt:(∑i∈I,(u i:ℚ)*budget a.denom) <
   ∑i∈I,((a.steps:ℚ)+1)*a.pay (r i):=by
  apply sum_lt_sum _ ⟨i,hi,h i hi hi'⟩
  intro j hj
  by_cases hu:0<u j
  · exact(h j hj hu).le
  rw[show u j=0 by omega,Nat.cast_zero,zero_mul]
  exact mul_nonneg (by positivity) (ha.1 j hj)
 rw[←sum_mul,←Nat.cast_sum,←mul_sum] at lt
 have hu:(a.steps:ℚ)+1≤(∑i∈I,u i:ℕ):=by exact_mod_cast bad
 apply lt.not_ge
 exact le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))
  (mul_le_mul_of_nonneg_right hu (by unfold budget;positivity))
def units(a:Lot)(r:Entry):ℕ:=
 min a.steps (⌈(((a.steps:ℚ)+1)*a.pay r/budget a.denom)⌉₊ - 1)
def collect(a:Lot)(r:Entry):ℚ:=
 if a.steps=0 then value a.weight*a.pay r else value a.weight*a.units r/a.steps
theorem earns(hd:0<a.denom){i:Entry}{n:ℕ}(hn:n≤a.steps)
  (h:(n:ℚ)*budget a.denom<((a.steps:ℚ)+1)*a.pay i):n≤a.units i:=by
 unfold units
 refine le_min hn (Nat.le_sub_one_of_lt ?_)
 exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by unfold budget;positivity:0<budget a.denom)).mpr h)
theorem total(ha:a.Full I r)(hd:0<a.denom):
  ∑i∈I,a.collect (r i)≤budget a.price:=by
 unfold collect price
 by_cases h:a.steps=0
 · simp only[h,ite_true,←mul_sum]
   refine le_trans (mul_le_mul_of_nonneg_left ha.2 (Dual.val_nn _)) ?_
   have hceil:a.denom≤(a.denom+99999999)/100000000*100000000:=by omega
   have hq:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hceil)
   unfold value rat budget
   push_cast at hq ⊢
   linarith only[hq]
 simp only[h,ite_false,←sum_div,←mul_sum,←Nat.cast_sum]
 have hu: ∑i∈I,a.units (r i)≤a.steps:=by
  apply split ha
  intro i _ hi
  have hlt:a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
   unfold units at *
   omega
  exact(lt_div_iff₀ (by unfold budget;positivity:0<budget a.denom)).mp (Nat.lt_ceil.mp hlt)
 apply(div_le_iff₀ (by positivity:(0:ℚ)<a.steps)).mpr
 have hq:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hu)
 unfold value rat budget
 push_cast at hq ⊢
 linarith only[hq]
end Lot
end Auction
end Iris71.Certificate.Corridor
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
section
open Finset Iris71.Dual
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Scheme
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{s:Scheme}
def price(s:Scheme)(upper:ℕ):=
 s.main*upper*500000+(s.lots.map Lot.price).sum
def charge(s:Scheme)(r:Entry):=
 value s.main*r.Q+(s.lots.map (fun a=>a.collect r)).sum
def valid(s:Scheme)(upper limit:ℕ):Bool:=
 decide (s.price upper=limit) && s.lots.all (fun a=>decide (0<a.denom))
def Covers(s:Scheme)(I:Finset ι)(r:ι→Entry):Prop:=
 (∀a∈s.lots,a.Full I r)∧ ∀i∈I,(r i).N≤ s.charge (r i)
theorem total_lots{l:List Lot}
  (h:∀a∈l,a.Full I r)(hd:∀a∈l,0<a.denom):
  ∑i∈I,(l.map (fun a=>a.collect (r i))).sum≤budget (l.map Lot.price).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (a.price+(l.map Lot.price).sum) =
   budget a.price+budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
  exact add_le_add (Lot.total (h a (by simp)) (hd a (by simp)))
   (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)) (fun x hx=>hd x (List.mem_cons_of_mem _ hx)))
theorem total{upper limit:ℕ}(hs:s.valid upper limit=true)(hc:s.Covers I r)
  (hq:(∑i∈I,(r i).Q)≤rat 200 upper):
  ∑i∈I,(r i).N≤budget limit:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 rw[←hs.1,price]
 apply le_trans (sum_le_sum hc.2)
 unfold charge
 rw[sum_add_distrib,←mul_sum]
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
  (total_lots hc.1 hs.2)) ?_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
theorem below{i j:Bin}{limit M E:ℕ}(hs:s.valid i.hi limit=true)
  (hc:s.Covers I r)(hq:(∑a∈I,(r a).Q)≤rat 200 i.hi)
  (hf:(Settlement.mkFrame M E i j).safe limit)
  {card:ℕ}(he:(card:ℚ)/Settlement.scale ≤
    (∑a∈I,(r a).N)+(Settlement.mkFrame M E i j).bill):
  card<264940000000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,hb⟩:=hf
 have hu:=total hs hc hq
 apply(Nat.cast_lt (α:=ℚ)).mp
 unfold budget at hu
 unfold Settlement.scale at he
 push_cast
 linarith only[he,hu,hb]
end Scheme
end
section
open Settlement
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
def fees0(b:Bin):Scheme:=
 if b.lo=0 then a0_0 else
 if b.lo=1900 then a0_1 else
 if b.lo=3000 then a0_2 else
 if b.lo=3900 then a0_3 else
 if b.lo=4500 then a0_4 else
 if b.lo=4830 then a0_5 else
 if b.lo=5080 then a0_6 else
 if b.lo=5250 then a0_7 else
 if b.lo=5380 then a0_8 else
 if b.lo=5480 then a0_9 else
 if b.lo=5570 then a0_10 else
 if b.lo=5650 then a0_11 else
 if b.lo=5720 then a0_12 else
 if b.lo=5780 then a0_13 else
 if b.lo=5830 then a0_14 else
 if b.lo=5870 then a0_15 else
 if b.lo=5910 then a0_16 else
 if b.lo=5940 then a0_17 else
 if b.lo=5970 then a0_18 else
 if b.lo=5987 then a0_19 else
 if b.lo=6004 then a0_20 else
 if b.lo=6021 then a0_21 else
 if b.lo=6038 then a0_22 else
 if b.lo=6055 then a0_23 else
 if b.lo=6072 then a0_24 else
 if b.lo=6089 then a0_25 else
 if b.lo=6106 then a0_26 else
 if b.lo=6123 then a0_27 else
 if b.lo=6140 then a0_28 else
 if b.lo=6160 then a0_29 else
 if b.lo=6190 then a0_30 else
 if b.lo=6220 then a0_31 else
 if b.lo=6250 then a0_32 else
 if b.lo=6280 then a0_33 else
 if b.lo=6300 then a0_34 else
 if b.lo=6320 then a0_35 else
 if b.lo=6340 then a0_36 else
 if b.lo=6360 then a0_37 else
 if b.lo=6380 then a0_38 else
 if b.lo=6400 then a0_39 else
 if b.lo=6420 then a0_40 else
 if b.lo=6440 then a0_41 else
 if b.lo=6460 then a0_42 else
 if b.lo=6480 then a0_43 else
 if b.lo=6500 then a0_44 else
 if b.lo=6520 then a0_45 else
 if b.lo=6545 then a0_46 else
 if b.lo=6570 then a0_47 else
 if b.lo=6600 then a0_48 else
 if b.lo=6630 then a0_49 else
 if b.lo=6660 then a0_50 else
 if b.lo=6700 then a0_51 else
 if b.lo=6760 then a0_52 else
 if b.lo=6820 then a0_53 else
 if b.lo=6880 then a0_54 else
 if b.lo=6920 then a0_55 else
 if b.lo=6960 then a0_56 else
 if b.lo=7000 then a0_57 else
 if b.lo=7100 then a0_58 else
 if b.lo=7250 then a0_59 else
 if b.lo=7500 then a0_60 else
 if b.lo=7800 then a0_61 else
 ⟨0,[]⟩
def fees1(b:Bin):Scheme:=
 if b.lo=0 then a1_0 else
 if b.lo=2500 then a1_1 else
 if b.lo=3700 then a1_2 else
 if b.lo=4500 then a1_3 else
 if b.lo=5000 then a1_4 else
 if b.lo=5400 then a1_5 else
 if b.lo=5700 then a1_6 else
 if b.lo=6000 then a1_7 else
 if b.lo=6300 then a1_8 else
 if b.lo=6600 then a1_9 else
 if b.lo=6900 then a1_10 else
 if b.lo=7200 then a1_11 else
 if b.lo=7500 then a1_12 else
 ⟨0,[]⟩
def fees2(b:Bin):Scheme:=
 if b.lo=0 then a2_0 else
 if b.lo=2500 then a2_1 else
 if b.lo=3700 then a2_2 else
 if b.lo=4500 then a2_3 else
 if b.lo=5000 then a2_4 else
 if b.lo=5400 then a2_5 else
 if b.lo=5700 then a2_6 else
 if b.lo=6000 then a2_7 else
 if b.lo=6300 then a2_8 else
 if b.lo=6600 then a2_9 else
 if b.lo=6900 then a2_10 else
 ⟨0,[]⟩
def fees3(b:Bin):Scheme:=
 if b.lo=0 then a3_0 else
 if b.lo=2500 then a3_1 else
 if b.lo=3700 then a3_2 else
 if b.lo=4500 then a3_3 else
 if b.lo=5000 then a3_4 else
 if b.lo=5400 then a3_5 else
 if b.lo=5700 then a3_6 else
 if b.lo=6000 then a3_7 else
 if b.lo=6300 then a3_8 else
 if b.lo=6600 then a3_9 else
 if b.lo=6900 then a3_10 else
 if b.lo=7200 then a3_11 else
 if b.lo=7500 then a3_12 else
 ⟨0,[]⟩
def fees4(_:Bin):Scheme:=a4_0
def fees(k:ℕ):=
 match k with
 | 0=>fees0
 | 1=>fees1
 | 2=>fees2
 | 3=>fees3
 | _=>fees4
def ready(k:ℕ):=(lane k).all fun b=>(fees k b).valid b.hi (price k b)
theorem verified(k:ℕ)(hk:k≤4)(i:Bin)(hi:i∈lane k):
  (fees k i).valid i.hi (price k i)=true:=by
 have h:ready k=true:=by interval_cases k<;>decide+kernel
 exact List.all_eq_true.mp h i hi
end
section
open Finset Iris71.Dual
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
/-- Each motion grid bounds *all* moments in the corresponding direction. -/
theorem Lot.of_grid{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}{T₀ TE:ℚ}
  {n:ℕ}{w ℓ:ℕ→ℚ}
  (grid:Grid I (fun i=>coord a.slot (r i)) (fun i=>(r i).t) T₀ TE n w ℓ)
  (times:Mass I (fun i=>coord a.slot (r i)) (fun i=>(r i).t) T₀ TE)
  (cap:∀j≤n,w j*max 0 (value a.stop-ℓ j)≤budget a.denom):
  a.Full I r:=by
 refine⟨fun i hi=>mul_nonneg (times.nonneg i hi) (le_max_left ..),?_⟩
 exact grid.moment times (by unfold budget;positivity) cap
namespace Quote
structure Applies(x:Quote) (r:Entry):Prop where
 nonneg:0≤r.N
 late:r.t≤value x.time
 child:value x.q*r.N≤r.Q
 slope:∀j,value (x.rate j)*r.N≤coord j r
 base:∀j,value (x.one j)≤coord j r
 count:value x.size*r.N≤1
variable{x:Quote}{r:Entry}{a:Lot}
theorem time_pay(u:x.Applies r):value (a.stop-x.time)≤ max 0 (value a.stop-r.t):=by
 rcases le_total x.time a.stop with h|h
 · rw[value,rat_sub h]
   exact(sub_le_sub_left u.late _).trans (le_max_right ..)
 rw[Nat.sub_eq_zero_of_le h]
 simpa[value,rat] using (le_max_left (0:ℚ) (value a.stop-r.t))
theorem earns(u:x.Applies r)(hd:0<a.denom):x.steps a≤a.units r:=by
 by_cases hn:x.steps a=0
 · rw[hn];exact Nat.zero_le _
 have ht:x.steps a*a.denom<x.one a.slot*((a.steps+1)*(a.stop-x.time)):=by
  have hm:=Nat.mul_le_mul_right a.denom (min_le_right a.steps
   ((x.one a.slot*((a.steps+1)*(a.stop-x.time))-1)/a.denom))
  have hl:=hm.trans (Nat.div_mul_le_self _ _)
  change x.steps a*a.denom≤_ at hl
  have hp:0<x.steps a*a.denom:=Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
  omega
 apply Lot.earns (n:=x.steps a) hd (min_le_left ..)
 have hh:value (x.one a.slot)*value (a.stop-x.time)≤a.pay r:=
  mul_le_mul (u.base _) (time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (by positivity:0≤(a.steps:ℚ)+1))
 have hq:=(Nat.cast_lt (α:=ℚ)).mpr ht
 unfold budget value rat
 push_cast [Nat.cast_sub] at hq ⊢
 linarith only[hq]
theorem ordinary(u:x.Applies r):
  budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot)*r.N ≤
   value a.weight*a.pay r:=by
 have hw:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (a.weight*(a.stop-x.time)) 100000000)
 have hb:budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot) ≤
   value a.weight*(value (x.rate a.slot)*value (a.stop-x.time)):=by
  have ha:=mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (x.rate a.slot))
  unfold value rat budget
  push_cast at ha ⊢
  linarith only[ha]
 have hx:0≤coord a.slot r:=(Dual.val_nn _).trans (u.base _)
 apply le_trans (mul_le_mul_of_nonneg_right hb u.nonneg)
 rw[mul_assoc,mul_right_comm _ (value (a.stop-x.time))]
 exact mul_le_mul_of_nonneg_left (mul_le_mul (u.slope _) (time_pay u) (Dual.val_nn _) hx) (Dual.val_nn _)
end Quote
end
section
set_option maxHeartbeats 1800000
namespace Quote
variable{x:Quote}{r:Entry}{a:Lot}{s:Scheme}
theorem lower(u:x.Applies r)(hd:0<a.denom):
  budget (x.earned a)*r.N≤a.collect r:=by
 unfold earned Lot.collect
 by_cases h:a.steps=0
 · simp only[h,ite_true]
   exact ordinary u
 simp only[h,ite_false]
 apply(le_div_iff₀ (by positivity:(0:ℚ)<a.steps)).mpr
 have hw:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (x.size*a.weight*x.steps a) a.steps)
 have hl:budget (x.size*a.weight*x.steps a/a.steps)*r.N*a.steps ≤
   (value x.size*r.N)*(value a.weight*x.steps a):=by
  have hy:=mul_le_mul_of_nonneg_right hw u.nonneg
  unfold value rat budget
  push_cast at hy ⊢
  linarith only[hy]
 apply hl.trans
 apply le_trans (mul_le_mul_of_nonneg_right u.count (mul_nonneg (Dual.val_nn _) (Nat.cast_nonneg _)))
 rw[one_mul]
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (earns u hd)) (Dual.val_nn _)
theorem all(u:x.Applies r){l:List Lot}(hd:∀a∈l,0<a.denom):
  budget (l.map x.earned).sum*r.N≤(l.map (fun a=>a.collect r)).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  rw[show budget (x.earned a+(l.map x.earned).sum) =
   budget (x.earned a)+budget (l.map x.earned).sum by unfold budget;push_cast;ring,add_mul]
  exact add_le_add (lower u (hd a (by simp))) (ih (fun i hi=>hd i (List.mem_cons_of_mem _ hi)))
theorem charge(u:x.Applies r){upper limit:ℕ}(hs:s.valid upper limit=true)
  (hc:10000000000000000≤x.score s):r.N≤ s.charge r:=by
 simp only[Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 have hb:1≤budget (x.score s):=by
  unfold budget
  exact(one_le_div (by norm_num:(0:ℚ)<10000000000000000)).mpr (by exact_mod_cast hc)
 have hp:budget (x.score s)=value s.main*value x.q+budget (s.lots.map x.earned).sum:=by
  unfold score budget value rat;push_cast;ring
 rw[hp] at hb
 apply le_trans (le_mul_of_one_le_left u.nonneg hb)
 rw[add_mul,mul_assoc]
 exact add_le_add (mul_le_mul_of_nonneg_left u.child (Dual.val_nn _)) (all u hs.2)
end Quote
theorem complete{ι:Type*}{I:Finset ι}{r:ι→Entry}
  {i j:Bin}{k M E card:ℕ}(hk:k≤4)(hi:i∈Settlement.lane k)
  (hf:(Settlement.mkFrame M E i j).safe (Settlement.price k i))
  (hq:(∑a∈I,(r a).Q)≤rat 200 i.hi)
  (hgrid:∀a∈(fees k i).lots,a.Full I r)
  (hrow:∀a∈I, ∃x:Quote,x.Applies (r a)∧10000000000000000≤x.score (fees k i))
  (he:(card:ℚ)/Settlement.scale≤(∑a∈I,(r a).N)+(Settlement.mkFrame M E i j).bill):
  card<264940000000000000:=by
 have hv:=verified k hk i hi
 refine Scheme.below hv ⟨hgrid,?_⟩ hq hf he
 intro a ha
 obtain⟨_,u,c⟩:=hrow a ha
 exact Quote.charge u hv c
end
end
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{L:Layers (value M)}
variable{k f:ℕ}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
/-- A family of child components at the divisor cutoff. The upper time
    limit still belongs to the original motion window. -/
structure Children(N:Net Ω (Fin 5)) (C:ℕ) (i j:Bin) where
 nodes:Finset (Ideal R)
 dim:Ideal R→ℕ
 hours:Ideal R→ℚ
 separate:∀a∈nodes, ∀b∈nodes,a≤b→a=b
 valid:∀a∈nodes,Child a (dim a)
 later:∀a∈nodes,Later N C a (dim a) (value 215000) (value j.gap) (value 170000) (hours a)
 nonneg:∀a∈nodes,0≤hours a
 stop:∀a∈nodes,hours a≤value (i.stop-215000)
def Children.due(c:Children N C i j)(p:Projection)(E:ℚ):=
 ∑a∈c.nodes,p.payment E (value 170000) (c.hours a) a (c.dim a)
theorem Children.both(c:Children N C i j)
  (s:Selection N G C E L f (Settlement.lane k) i j):
  max (c.due firstProjection E) (c.due secondProjection E)<rat 200 i.hi:=by
 apply max_lt
 · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop
 exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
  c.separate c.valid c.later c.nonneg c.stop
def GridBound{ι:Type}(I:Finset ι)(r:ι→Entry)(a:Lot):=
 ∃(n:ℕ) (w ℓ:ℕ→ℚ) (lo hi:ℚ),
  Grid I (fun b=>coord a.slot (r b)) (fun b=>(r b).t) lo hi n w ℓ ∧
  Mass I (fun b=>coord a.slot (r b)) (fun b=>(r b).t) lo hi ∧
  ∀b≤n,w b*max 0 (value a.stop-ℓ b)≤budget a.denom
/-- The remaining geometric and numerical input for the selected pair of windows. -/
structure Ledger(N:Net Ω (Fin 5)) (C M slope k:ℕ) (E:ℚ) (i j:Bin) (card:ℕ) where
 children:Children N C i j
 roots:Finset (Ideal R)
 row:Ideal R→Entry
 credit:(∑a∈roots,(row a).Q)≤children.due firstProjection E
 grid:∀a∈(fees k i).lots,GridBound roots row a
 quotes:∀a∈roots, ∃x:Quote,x.Applies (row a)∧10000000000000000≤x.score (fees k i)
 loss:(card:ℚ)/Settlement.scale≤(∑a∈roots,(row a).N)+(Settlement.mkFrame M slope i j).bill
theorem Ledger.bound{slope card:ℕ}(a:Ledger N C M slope k E i j card)(hk:k≤4)
  (s:Selection N G C E L f (Settlement.lane k) i j)
  (hf:(Settlement.mkFrame M slope i j).safe (Settlement.price k i)):
  card<264940000000000000:=by
 have hq:=(max_lt_iff.mp (a.children.both s)).1
 refine complete hk s.located.row hf (a.credit.trans hq.le) ?_ a.quotes a.loss
 intro b hb
 obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=a.grid b hb
 exact Lot.of_grid hg hm hc
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
section
open Finset Iris71.Dual
variable{n d a b:ℕ}{x y:ℚ}{e:Dual.Entry}
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
/-- An upper bound for a coordinate and its lower price per point give an
    inverse population estimate. A zero denominator simply gives no estimate. -/
theorem portion_bound(hx:0≤x)(h:value n*x≤y)(h':y≤value d):
  value (portion n d)*x≤1:=by
 by_cases hd:d=0
 · simp[hd,portion,value,rat]
 have hd':0<value d:=val_pos (Nat.pos_of_ne_zero hd)
 have he:value (portion n d)*value d≤value n:=by
  have hi:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (n*100000000) d)
  unfold value rat portion
  push_cast at hi ⊢
  linarith only[hi]
 apply le_of_mul_le_mul_right _ hd'
 rw[one_mul,mul_right_comm]
 exact(mul_le_mul_of_nonneg_right he hx).trans (h.trans h')
theorem more_portion(h:value a*x≤1)(k:value b*x≤1):
  value (max a b)*x≤1:=by
 rcases le_total a b with hab|hba
 · rw[max_eq_right hab];exact k
 rw[max_eq_left hba];exact h
namespace Price
structure Covers(p:Price) (e:Dual.Entry):Prop where
 nonneg:0≤e.N
 late:e.t≤value p.time
 child:value p.q*e.N≤e.Q
 base:value p.g*e.N≤e.g
 left:value p.h*e.N≤e.h
 direct:value p.direct*e.N≤e.H
 reverse:value p.other*e.N≤e.J
 jet:value p.jet≤e.g
 height:value p.front≤e.h
 fee:e.N≤value p.fee
 first:value p.g*e.N≤value p.first
 second:value p.h*e.N≤value p.second
variable{p:Price}{hi:ℕ}
theorem Covers.applies(z:p.Covers e)(he:e.Q≤rat 200 hi):(p.quote hi).Applies e:=by
 refine⟨z.nonneg,z.late,z.child,?_,?_,?_⟩
 · rintro (_|_|_|i)
   · exact z.base
   · exact z.left
   · exact z.direct
   · exact z.reverse
 · rintro (_|_|_|i)
   · exact z.jet
   · exact z.height
   · change value 0≤e.H;rw[show value 0=0 by norm_num[value,rat]];exact(mul_nonneg (val_nn _) z.nonneg).trans z.direct
   · change value 0≤e.J;rw[show value 0=0 by norm_num[value,rat]];exact(mul_nonneg (val_nn _) z.nonneg).trans z.reverse
 · have hs:value 100000000*e.N≤e.N:=by norm_num[value,rat]
   have hq:e.Q≤value (hi*500000):=he.trans_eq (by unfold value rat;push_cast;ring)
   exact more_portion (more_portion (portion_bound z.nonneg hs z.fee)
   (portion_bound z.nonneg z.child hq)) (more_portion
    (portion_bound z.nonneg le_rfl z.first) (portion_bound z.nonneg le_rfl z.second))
end Price
end
section
open Iris71.Dual
section
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 25000
variable{m:Sheet}{s:Script}{p:Part}{n i k:ℕ}{e:Entry}{P:ℕ→ Prop}
structure Part.Holds(p:Part) (m:Sheet) (k:ℕ) (P:ℕ→ Prop) (e:Entry):Prop where
 order:p.i≤p.j
 stop:p.j≤ m.n
 before:value (m.tick p.i)≤e.t
 after:e.t≤value (m.tick p.j)
 path:P p.tag
 near:9≤k→value p.lo≤e.G
 far:9≤k→e.G≤value p.hi
structure RouteData(m:Sheet) (k:ℕ) (P:ℕ→ Prop) (e:Entry):Prop where
 split:∀a,3<k→k<9→ P a→(m.book a).l≠0 →
  P (m.book a).l∨P (m.book a).r
 cap:∀p:Part,p.Holds m k P e→9≤k→e.G≤value ((m.window p).cap k)
 axis:∀p:Part,p.Holds m k P e→3<k→k<9 →
  (m.book p.tag).possible (m.window p)=true
 prices:∀(p:Part) (v y:ℕ),p.Holds m k P e →
  m.legal p k v y=true→(m.ticket p k v y).Covers e
theorem RouteData.high(h:RouteData m k P e)(hp:p.Holds m k P e)(hk:9≤k):
  e.G≤value (m.top p k):=by
 unfold Sheet.top
 rcases le_total p.hi ((m.window p).cap k) with hl|hr
 · rw[min_eq_left hl];exact hp.far hk
 rw[min_eq_right hr];exact h.cap p hp hk
theorem RouteData.occupied(h:RouteData m k P e)(hp:p.Holds m k P e):
  m.vacant p k=false:=by
 unfold Sheet.vacant
 split_ifs with h₁ h₂
 · rfl
 · simp only[h.axis p hp (by omega) h₂,Bool.not_true]
 have he:=val_le.mp ((hp.near (by omega)).trans (h.high hp (by omega)))
 exact decide_eq_false (Nat.not_lt.mpr he)
theorem RouteData.branch{t:ℕ}(h:RouteData m k P e)(hp:p.Holds m k P e)
  (ok:t=1∨9≤k∨3<k∧(m.book p.tag).l≠0):
  (m.child p k t false).Holds m k P e∨(m.child p k t true).Holds m k P e:=by
 have ha:=hp.order
 have hb:=hp.stop
 have h₀:p.i≤(p.i+p.j)/2:=by omega
 have h₁:(p.i+p.j)/2≤p.j:=by omega
 by_cases ht:t=1
 · subst t
   rcases le_total e.t (value (m.tick ((p.i+p.j)/2))) with hl|hr
   · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.near,hp.far⟩
   exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.near,hp.far⟩
 by_cases hk:k<9
 · have hx:3<k∧(m.book p.tag).l≠0:=
    (ok.resolve_left ht).resolve_left (not_le.mpr hk)
   simp only[Sheet.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
   rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
   · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.near,hp.far⟩
   exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.near,hp.far⟩
 simp only[Sheet.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
 rcases le_total e.G (value ((p.lo+m.top p k)/2)) with hl|hr
 · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.near,fun _=>hl⟩
 exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _=>hr,h.high hp⟩
def Covered(m:Sheet)(e:Entry):= ∃a:Price,a.Covers e∧m.earned a=true
theorem Script.sound(h:RouteData m s.kind P e)(hp:p.Holds m s.kind P e)
  (hc:s.check m n p i=true):Covered m e:=by
 induction n generalizing p i with
 | zero=>simp[check] at hc
 | succ n ih=>
  rw[check] at hc
  split at hc
  · simp only[Sheet.leaf,h.occupied hp,Bool.false_or,Bool.and_eq_true] at hc
    exact⟨_,h.prices p _ _ hp hc.1,hc.2⟩
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases h.branch hp hc.1.1 with hl|hr
  · exact ih hl hc.1.2
  exact ih hr hc.2
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
theorem Passed.mem{m:Sheet}{s:Script}{l:List Script}(h:Passed m l)
  (hs:s∈l):s.fits m=true:=by
 induction h with
 | nil=>simp at hs
 | step a _ ih=>
  rcases List.mem_cons.mp hs with h|h
  · subst s;exact a
  exact ih h
def QuotePanel.Classified(p:QuotePanel)(e:Entry):Prop:=
 p.free.Covers e∨ ∃s∈p.scripts, ∃P:ℕ→ Prop,RouteData p.sheet s.kind P e ∧
  (p.sheet.beginAt s).Holds p.sheet s.kind P e
theorem Verified.covered{p:QuotePanel}{e:Entry}(h:Verified p)(he:p.Classified e):
  Covered p.sheet e:=by
 rcases he with u|⟨s,hs,P,hp,hq⟩
 · exact⟨p.free,u,h.free⟩
 exact Script.sound hp hq (h.rows.mem hs)
end
end
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable{e:Entry}{w:Span}{k l u cap top q:ℕ}{p:Tariff}{a:Bounds}
/-- Common constraints for the five possible families of components. -/
structure Component(p:Tariff) (w:Span) (e:Entry):Prop where
 points:0≤e.N
 ceiling:e.N≤265
 late:e.t≤val w.time
 pay:e.Q≤rat 200 p.hi
 control:val p.tax.s*e.Q≤e.H
 degree:0≤e.G
 height:0≤e.H
 other:0≤e.J
 half:e.G/2≤e.J
theorem Component.left(c:Component p w e):0≤e.g∧0≤e.h:=by
 unfold Entry.g Entry.h
 constructor<;>split<;>first | exact c.degree | exact c.height | exact le_rfl
theorem Component.under(c:Component p w e)(hr:val q*e.N≤e.Q):
  val (times p.tax.s q)*e.N≤e.H:=by
 apply le_trans (mul_le_mul_of_nonneg_right (times_le _ _) c.points)
 rw[mul_assoc]
 exact(mul_le_mul_of_nonneg_left hr (val_nn _)).trans c.control
theorem Component.share(c:Component p w e)(hr:val q*e.N≤e.Q)(n:ℕ):
  val («over» (times n q) (p.hi*500000))*e.N ≤ val n := by
 have hx:e.Q≤val (p.hi*500000):=c.pay.trans_eq (by unfold val rat unit;push_cast;ring)
 have hy:=mul_le_mul_of_nonneg_left (hr.trans hx) (val_nn n)
 rcases Nat.eq_zero_or_pos (p.hi*500000) with h|h
 · rw [h];simpa [«over»] using val_nn n
 apply le_of_mul_le_mul_right _ (val_pos h)
 rw[mul_right_comm]
 apply le_trans (mul_le_mul_of_nonneg_right ((over_le _ _).trans (times_le _ _)) c.points)
 rw[mul_assoc]
 exact hy
theorem maximum{n m:ℕ}{b:ℚ}(hz:0≤e.N)
  (h:val n*e.N≤b)(h':val m*e.N≤b):val (max n m)*e.N≤b:=by
 rw[val_max,max_mul_of_nonneg _ _ hz]
 exact max_le h h'
structure Curve(p:Tariff) (w:Span) (e:Entry) (k l u cap top q:ℕ):Prop where
 child:val q*e.N≤e.Q
 g:val l≤e.G
 h:e.H≤val cap
 population:e.N≤val top
 under:e.G/2+val u*e.N≤e.H
 jet:k≠9∧k≠11→e.g=e.G∧e.G≤val (if k=10 then w.g else w.G)
 front:k≠9→e.h=e.H∧e.H≤val (if k=10 then w.h else if k=11 then w.J else w.H)
theorem Curve.base(f:Curve p w e k l u cap top q)(c:Component p w e):
  val (perDegree l u cap top)*e.N≤e.G:=by
 apply maximum c.points
 · exact(mul_le_mul_of_nonneg_left f.population (val_nn _)).trans ((over_le ..).trans f.g)
 have hl:val u*e.N≤val (cap-l/2):=by
  rw[val_ramp]
  apply le_max_of_le_right
  linarith only[f.under,f.h,f.g,val_half l]
 rcases Nat.eq_zero_or_pos (cap-l/2) with he|he
 · rw [he];simpa [«over»] using c.degree
 have hh:=((over_le _ (cap-l/2)).trans (times_le l u)).trans
  (mul_le_mul_of_nonneg_right f.g (val_nn _))
 apply le_of_mul_le_mul_right _ (val_pos he)
 rw[mul_right_comm]
 apply le_trans (mul_le_mul_of_nonneg_right hh c.points)
 rw[mul_assoc]
 exact mul_le_mul_of_nonneg_left hl c.degree
theorem Curve.covers(f:Curve p w e k l u cap top q)(c:Component p w e):
  (p.direct w k l u cap top q).Covers e:=by
 have hb:=f.base c
 have hh:val (max (perDegree l u cap top/2+u) (times p.tax.s q))*e.N≤e.H:=by
  apply maximum c.points _ (c.under f.child)
  rw[val_add,add_mul]
  have hl:=mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
  linarith only[hl,hb,f.under]
 have hb':=mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
 have hx:val l/2≤e.H:=by
  linarith only[f.under,f.g,mul_nonneg (val_nn u) c.points]
 refine⟨c.points,c.late,f.child,?_,?_,hh,?_,?_,?_,?_,?_,?_⟩
 · change val (if k≠9∧k≠11 then perDegree l u cap top else 0)*e.N≤e.g
   split
   · exact hb.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if k=9 then 0 else _)*e.N≤e.h
   split
   · simpa using c.left.2
   exact hh.trans_eq (f.front (by assumption)).1.symm
 · change val (perDegree l u cap top/2)*e.N≤e.J
   linarith only[hb',hb,c.half]
 · change val (if (k≠9∧k≠11)∧0<perDegree l u cap top then l else 0)≤e.g
   split
   · rename_i h
     exact f.g.trans_eq (f.jet h.1).1.symm
   simpa using c.left.1
 · simp only[Tariff.direct]
   split
   · rename_i h
     exact((val_half _).trans hx).trans_eq (f.front h.1).1.symm
   exact val_zero.le.trans c.left.2
 · change e.N≤val (265*unit)
   rw[val_whole];norm_num;exact c.ceiling
 · simp only[Tariff.direct]
   split
   · exact hb.trans (f.jet (by assumption)).2
   simp only[show value 0=0 from val_zero,zero_mul]
   exact val_nn _
 · simp only[Tariff.direct]
   split
   · simp only[show value 0=0 from val_zero,zero_mul]
     exact val_nn _
   exact hh.trans (f.front (by assumption)).2
structure Axial(p:Tariff) (w:Span) (e:Entry) (a:Bounds) (q:ℕ):Prop where
 debit:val q*e.N≤e.Q
 limit:e.N≤val a.fee
 degree:val a.G≤e.G
 height:val a.H≤e.H
 other:val a.J≤e.J
 base:val a.g*e.N≤e.G
 front:val a.h*e.N≤e.H
 reverse:val a.j*e.N≤e.J
 jet:2≤a.mode→e.g=e.G∧e.G≤val (if a.mode=2 then w.g else w.G)
 left:a.mode≠0→e.h=e.H∧e.H≤val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H)
def ratio (p : Tariff) (n b q : ℕ) := max b («over» (times n q) (p.hi*500000))
def axisFace(p:Tariff)(w:Span)(a:Bounds)(q:ℕ):Price:=
 let g:=ratio p a.G a.g q
 let h:=max (ratio p a.H a.h q) (times p.tax.s q)
 let j:=ratio p a.J a.j q
 ⟨w.time,q,if 2≤a.mode then g else 0,if a.mode=0 then 0 else h,h,j,
  if 2≤a.mode then a.G else 0,if a.mode=0 then 0 else a.H,a.fee,
  if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else if a.mode=1 then w.J else w.H⟩
theorem Axial.face(f:Axial p w e a q)(c:Component p w e):
  (axisFace p w a q).Covers e:=by
 have hb:val (ratio p a.G a.g q)*e.N≤e.G:=
  maximum c.points f.base ((c.share f.debit a.G).trans f.degree)
 have hh:val (max (ratio p a.H a.h q) (times p.tax.s q))*e.N≤e.H:=
  maximum c.points (maximum c.points f.front ((c.share f.debit a.H).trans f.height))
   (c.under f.debit)
 have hj:val (ratio p a.J a.j q)*e.N≤e.J:=
  maximum c.points f.reverse ((c.share f.debit a.J).trans f.other)
 refine⟨c.points,c.late,f.debit,?_,?_,hh,hj,?_,?_,f.limit,?_,?_⟩
 · change val (if 2≤a.mode then ratio p a.G a.g q else 0)*e.N≤e.g
   split
   · exact hb.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if a.mode=0 then 0 else _)*e.N≤e.h
   split
   · simpa using c.left.2
   exact hh.trans_eq (f.left (by assumption)).1.symm
 · change val (if 2≤a.mode then a.G else 0)≤e.g
   split
   · exact f.degree.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if a.mode=0 then 0 else a.H)≤e.h
   split
   · simpa using c.left.2
   exact f.height.trans_eq (f.left (by assumption)).1.symm
 · simp only[axisFace]
   split
   · exact hb.trans (f.jet (by assumption)).2
   simp only[show value 0=0 from val_zero,zero_mul]
   exact val_nn _
 · simp only[axisFace]
   split
   · simp only[show value 0=0 from val_zero,zero_mul]
     exact val_nn _
   exact hh.trans (f.left (by assumption)).2
theorem Axial.covers{i rt:ℕ}(f:Axial p w e a (p.axisPrice w a i rt).q)
  (c:Component p w e):(p.axisPrice w a i rt).Covers e:=f.face c
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
variable{e:Entry}{w:Span}{k l u cap top q:ℕ}{p:Tariff}{a:Bounds}
variable{m:Sheet}{s:Script}{P:ℕ→ Prop}{b:QuotePanel}
structure Inputs where
 charge:ℕ
 cap:ℕ
 top:ℕ
 q:ℕ
def numbers(p:Tariff)(w:Span)(k l d v y:ℕ):Inputs:=
 let f:=p.tax
 if k≤11 then
  ⟨«over» (f.lowAt k*reciprocalN (f.L₀*lowDegreeN d)) (lowDegreeN d),
   if k=9 then w.C else if k=10 then min w.C w.h else if k=11 then w.J else w.H,
   if k=9 then 417619641 else 265*unit,p.project w.r (lowDegreeN d) w.C⟩
 else
  let h:=w.H-l/2
  let n:=reciprocalN (f.L₂*d)
  let u := if k=12 then «over» (f.high*n) (areaCostN d) else if k=13 then
   «over» unit (timesUp f.g₁ (timesUp d d)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp d h))
   else 0
  let top:=if k=14∧0<n then min (265*unit)
   (timesUp f.d₁ (timesUp d (w.J-l/2))+timesUp f.d₂ y) else 265*unit
  let q:=p.project w.r (if k=12 then Tariff.jetAtN d w.r else Tariff.inv d w.r v) w.H
  ⟨u,w.H,top,q⟩
theorem numbers_eq(p:Tariff)(w:Span)(k l d v y:ℕ):
  let x:=numbers p w k l d v y
  p.curvePrice w k l d v y=p.direct w k l x.charge x.cap x.top x.q:=by
 by_cases h:k≤11<;>simp only[numbers,Tariff.curvePrice,h,if_true,if_false]
structure FixedData(p:Tariff) (w:Span) (e:Entry) (k:ℕ):Prop where
 child:val (p.pay w.r 0)*e.N≤e.Q
 proper:k=1 →
  val («over» unit (max 6000000 (timesUp p.tax.proper (w.C+35*unit)))) * e.N ≤ e.H
 second : k=2 → val («over» unit 3030000)*e.N ≤ e.J
 small:k≠1→k≠2 →
  let x:=max w.G w.J+38*unit
  val («over» unit (timesUp p.tax.curve (timesUp x x))) * e.N ≤ e.H ∧
  e.h=e.H∧e.H≤val w.J
theorem FixedData.covers(f:FixedData p w e k)(c:Component p w e):
  (p.fixed k w).Covers e:=by
 have hz:val 0*e.N=0:=by simp
 have hv:e.N≤val (265*unit):=by rw[val_whole];norm_num;exact c.ceiling
 have he:=c.left
 have h₀:=hz.le.trans he.1
 have h₁:=hz.le.trans he.2
 have b:=val_zero.le.trans he.1
 have d:=val_zero.le.trans he.2
 have n:val 0*e.N≤val 0:=hz.le.trans val_zero.ge
 unfold Tariff.fixed
 dsimp only
 split
 next h=>exact⟨c.points,c.late,f.child,h₀,h₁,f.proper h,hz.le.trans c.other,b,d,hv,n,n⟩
 next h=>
  split
  next h'=>exact⟨c.points,c.late,f.child,h₀,h₁,hz.le.trans c.height,f.second h',b,d,hv,n,n⟩
  next h'=>
   obtain⟨hm,ha,hb⟩:=f.small h h'
   exact⟨c.points,c.late,f.child,h₀,hm.trans_eq ha.symm,hm,hz.le.trans c.other,b,d,hv,n,hm.trans hb⟩
def Evaluated(m:Sheet)(u:Part)(k v y:ℕ)(e:Entry):=
 let w:=m.window u
 let p:=m.law
 if k≤3 then FixedData p w e k
 else if k<9 then
  let a:=m.book u.tag
  Axial p w e a (p.axisPrice w a (v%16) (v/16)).q
 else
  let x:=numbers p w k u.lo (m.top u k) v y
  Curve p w e k u.lo x.charge x.cap x.top x.q
theorem Evaluated.covers{v y:ℕ}{z:Part}(h:Evaluated m z k v y e)
  (c:Component m.law (m.window z) e):(m.ticket z k v y).Covers e:=by
 simp only[Evaluated] at h
 unfold Sheet.ticket
 split_ifs at h ⊢
 · exact h.covers c
 · exact h.covers c
 rw[numbers_eq]
 exact h.covers c
structure Assessment(m:Sheet) (s:Script) (e:Entry) (P:ℕ→ Prop):Prop where
 start:(m.beginAt s).Holds m s.kind P e
 split:∀a,3<s.kind→s.kind<9→ P a→(m.book a).l≠0 →
  P (m.book a).l∨P (m.book a).r
 cap:∀p:Part,p.Holds m s.kind P e→9≤ s.kind→e.G≤value ((m.window p).cap s.kind)
 axis:∀p:Part,p.Holds m s.kind P e→3<s.kind→s.kind<9 →
  (m.book p.tag).possible (m.window p)=true
 component:∀p:Part,p.Holds m s.kind P e→ Component m.law (m.window p) e
 rate:∀(p:Part) (v y:ℕ),p.Holds m s.kind P e →
  m.legal p s.kind v y=true→Evaluated m p s.kind v y e
theorem Assessment.route(u:Assessment m s e P):RouteData m s.kind P e:=
 ⟨u.split,u.cap,u.axis,fun x v y hx hy=>
  (u.rate x v y hx hy).covers (u.component x hx)⟩
def QuotePanel.Assessed(p:QuotePanel)(e:Entry):=
 (0≤e.N∧e.N≤265∧e.t≤val p.stop∧value p.free.q*e.N≤e.Q ∧
  0≤e.g∧0≤e.h∧0≤e.H∧0≤e.J) ∨
 ∃s∈p.scripts, ∃P,Assessment p.sheet s e P
theorem QuotePanel.Assessed.classified(z:b.Assessed e):b.Classified e:=by
 rcases z with ⟨hn,hm,ht,hq,hg,hh,hH,hJ⟩|⟨v,hv,P,hP⟩
 · have hz:val 0*e.N=0:=by simp
   have hv:e.N≤val (265*unit):=by rw[val_whole];norm_num;exact hm
   have hh':val 0*e.N≤val 0:=hz.le.trans val_zero.ge
   exact Or.inl ⟨hn,ht,hq,hz.le.trans hg,hz.le.trans hh,hz.le.trans hH,hz.le.trans hJ,
    val_zero.le.trans hg,val_zero.le.trans hh,hv,hh',hh'⟩
 exact Or.inr ⟨v,hv,P,hP.route,hP.start⟩
end
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
def Tariff.phase(p:Tariff):Phase:=
 let f:=p.tax
 ⟨f.C,f.L,f.L₀,f.L₂,f.base,f.s,0,0,f.axis,f.loss,f.proper,f.curve⟩
def OpenAt(e:Entry)(r:ℚ):Prop:=
 val 900000<e.t∧0<r∧r≤e.t-val 215000
def Tariff.limit(p:Tariff)(r:ℚ):=
 let y:=r+val 170000
 y^2*p.goal/max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)
def Tariff.receipt(p:Tariff)(s r:ℚ):=min (p.limit r) (max (p.phase.cart r) s)
def Tariff.Paid(p:Tariff)(e:Entry)(f:ℚ→ℚ):=
 ∀r,OpenAt e r→p.receipt (f r) r*e.N≤e.Q
def Tariff.Projected(p:Tariff)(e:Entry)(d:ℚ→ℚ):=
 ∀c≥e.H,p.Paid e (fun r=>p.phase.direct r (val 101000000*d r) c)
variable{w:Span}{p:Tariff}{e:Entry}{q d c r:ℕ}{f:ℚ→ℚ}
theorem Span.live(hw:val w.start≤e.t)(hr:0<w.r):OpenAt e (val w.r):=by
 have lt:900000<w.start:=by
  unfold r at hr
  split at hr<;>omega
 refine⟨(lt_of_not_ge (mt val_le.mp (not_le.mpr lt))).trans_le hw,val_pos hr,?_⟩
 unfold r
 rw[if_neg (not_le.mpr lt)]
 rw[val_ramp,max_eq_right (sub_nonneg.mpr (val_le.mpr (by omega:215000≤w.start)))]
 exact sub_le_sub hw le_rfl
theorem floor_div(a b:ℕ):((a/b:ℕ):ℚ)≤(a:ℚ)/b:=by
 by_cases hb:b=0
 · simp[hb]
 apply(le_div_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hb):(0:ℚ)<b)).mpr
 exact_mod_cast Nat.div_mul_le_self a b
theorem Tariff.limit_bound(p:Tariff)(r:ℕ):val (p.eta r)≤p.limit (val r):=by
 let y:=r+170000
 let a:=y*y*p.goal
 let b:=max (p.rect*1000000) (10*p.slope*y+1000000*p.rel)
 change ((a/b:ℕ):ℚ)/100000000≤_
 apply le_trans (div_le_div_of_nonneg_right (floor_div a b) (by norm_num:(0:ℚ)≤100000000))
 have h:(b:ℚ)=max (p.rect/100:ℚ) (10*p.slope*val y+p.rel/100)*100000000:=by
  unfold b
  rw[max_mul_of_nonneg _ _ (by norm_num:(0:ℚ)≤100000000)]
  unfold val rat unit
  push_cast
  congr 1<;>ring
 rw[h]
 unfold limit
 rw[←val_add]
 change (a:ℚ)/_/100000000≤val y^2*p.goal/_
 unfold a y val rat unit
 push_cast
 exact le_of_eq (by ring)
theorem Tariff.Paid.local(h:p.Paid e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)
  (left:val w.start≤e.t)
  (guess:OpenAt e (val w.r)→val q≤f (val w.r)):
  val (p.pay w.r q)*e.N≤e.Q:=by
 rcases Nat.eq_zero_or_pos w.r with he|hr
 · simp[Tariff.pay,he,hq]
 have a:=Span.live left hr
 apply le_trans _ (h _ a)
 apply mul_le_mul_of_nonneg_right _ hn
 unfold Tariff.pay Tariff.receipt
 rw[if_neg hr.ne',val_min,val_max]
 exact min_le_min (Tariff.limit_bound p w.r)
  (max_le_max (Phase.cartN_le (P:=p.phase) hp hr) (guess a))
theorem Tariff.Projected.bill(u:p.Projected e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)(left:val w.start≤e.t)
  (hc:0<c)(hh:e.H≤val c)
  (hd:OpenAt e (val w.r)→0<f (val w.r)∧f (val w.r)≤val d):
  val (p.project w.r d c)*e.N≤e.Q:=by
 apply(u _ hh).local hp hn hq left
 intro ha
 obtain⟨hl,hr⟩:=hd ha
 exact p.phase.directN_le w.r (mul_pos (val_pos Dp) hl)
  ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
def Span.range(w:Span):Window:=⟨w.start,w.time,w.G,w.J,w.g,w.h,w.C⟩
structure Span.Inside(w:Span) (z:Entry):Prop where
 left:val w.start≤z.t
 right:z.t≤val w.time
 G:z.sG≤val w.G
 H:z.sH≤val (if z.family= .front then w.J else w.H)
 J:z.sJ≤val w.J
 g:z.g≤val w.g
 h:z.h≤val w.h
 front:z.H≤val w.C
 back:z.J≤val w.C
def kinds:List ℕ:=[1,2,3,4,5,6,7,9,10,11,12,13,14]
def QuotePanel.well(p:QuotePanel):Bool:=
 let m:=p.sheet
 decide (m.tick 0=215000∧m.tick m.n=p.stop∧900000<p.stop∧0< m.law.tax.C) &&
 kinds.all (fun k=>p.scripts.any fun s=>decide (s.kind=k))
structure Observed(b:QuotePanel) (e:Entry):Prop where
 start:val 215000≤e.t
 stop:e.t≤val b.stop
 count:0≤e.N
 ceiling:e.N≤265
 debit:0≤e.Q
 pay:e.Q≤rat 200 b.sheet.law.hi
 control:val b.sheet.law.tax.s*e.Q≤e.H
 degree:0≤e.G
 height:0≤e.H
 other:0≤e.J
 low:e.G/2≤e.H
 half:e.G/2≤e.J
 plain:b.sheet.law.Paid e (fun _=>0)
 rows:∀j≤b.sheet.n,e.t≤val (b.sheet.tick j) →
  let w:=b.sheet.row j
  e.sG≤val w.G∧e.sH≤val (if e.family= .front then w.J else w.H)∧e.sJ≤val w.J∧e.g≤val w.g ∧
  e.h≤val w.h∧e.H≤val w.C∧e.J≤val w.C
variable{b:QuotePanel}{e:Entry}{s:Script}{k:ℕ}{x:Part}{P:ℕ→ Prop}
theorem QuotePanel.setup(h:b.well=true):
  b.sheet.tick 0=215000∧b.sheet.tick b.sheet.n=b.stop ∧
  900000<b.stop∧0<b.sheet.law.tax.C:=by
 exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
theorem QuotePanel.script(h:b.well=true)(hk:k∈kinds):∃s∈b.scripts,s.kind=k:=by
 obtain⟨s,hs,he⟩:=List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k hk)
 exact⟨s,hs,of_decide_eq_true he⟩
theorem Observed.window(h:Observed b e)(u:x.Holds b.sheet k P e):
  (b.sheet.window x).Inside e:=by
 obtain⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩:=h.rows _ u.stop u.after
 exact⟨u.before,u.after,a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩
theorem Observed.component(h:Observed b e)(u:x.Holds b.sheet k P e):
  Component b.sheet.law (b.sheet.window x) e:=
 ⟨h.count,h.ceiling,u.after,h.pay,h.control,h.degree,h.height,h.other,h.half⟩
theorem Observed.last(h:Observed b e)(a:b.well=true)(t:e.t=val b.stop):
  b.Assessed e:=by
 let w:Span:=⟨b.stop,b.stop,0,0,0,0,0,0⟩
 have u:=a
 obtain⟨_,_,hl,hp⟩:=QuotePanel.setup u
 have hq:=h.plain.local (w:=w) (q:=0) hp h.count h.debit t.ge (fun _=>val_zero.le)
 have hr:w.r=b.stop-215000:=if_neg (not_le.mpr hl)
 rw[hr] at hq
 have hg:0≤e.g:=by unfold Entry.g;split<;>first | exact h.degree | exact le_rfl
 have hh:0≤e.h:=by unfold Entry.h;split<;>first | exact h.height | exact le_rfl
 refine Or.inl ⟨h.count,h.ceiling,h.stop,?_,hg,hh,h.height,h.other⟩
 simp only[QuotePanel.free]
 exact hq
def FixedCase(p:Tariff)(e:Entry)(k:ℕ):Prop:=
 (k=1→ ∀x≥e.H,e.N≤p.phase.smallFee x*e.H) ∧
 (k=2→e.N≤val 3030000*e.J) ∧
 (k≠1→k≠2→(e.family= .front∨e.family= .full) ∧
  ∀x≥e.sG,e.sH≤x→e.N≤p.phase.curveFee x*e.H)
theorem Observed.fixed(h:Observed b e)(a:b.well=true)
  (u:x.Holds b.sheet k P e)(f:FixedCase b.sheet.law e k):
  FixedData b.sheet.law (b.sheet.window x) e k:=by
 let w:=(b.sheet.window x).range
 have hw:(b.sheet.window x).Inside e:=h.window u
 have hp:=(QuotePanel.setup a).2.2.2
 refine⟨h.plain.local (w:=b.sheet.window x) hp h.count h.debit u.before (fun _=>val_zero.le),?_,?_,?_⟩
 · intro hk
   exact inverse_charge h.height ((f.1 hk _ hw.front).trans
    (mul_le_mul_of_nonneg_right (b.sheet.law.phase.smallN_bound w) h.height))
 · intro hk
   exact inverse_charge h.other (f.2.1 hk)
 intro h₁ h₂
 obtain⟨hf,he⟩:=f.2.2 h₁ h₂
 have hg:=hw.G.trans (val_le.mpr (le_max_left w.G w.H))
 have hfront:e.sH≤val w.H:=by
  apply hw.H.trans
  apply val_le.mpr
  change _≤(b.sheet.window x).J
  split
  · exact le_rfl
  exact le_max_left _ _
 have hh:=hfront.trans (val_le.mpr (le_max_right w.G w.H))
 have hsmall:=(he _ hg hh).trans
  (mul_le_mul_of_nonneg_right (b.sheet.law.phase.curveN_bound w) h.height)
 refine⟨inverse_charge h.height hsmall,?_,?_⟩
 · rcases hf with u|u<;>simp[Entry.h,u,Family.useH]
 have hs:=hfront
 rcases hf with v|v<;>simpa[Entry.sH,v,Family.strongH,w,Span.range] using hs
theorem Observed.minor(h:Observed b e)(a:b.well=true)
  (hk:k∈kinds)(hu:k≤3)(f:FixedCase b.sheet.law e k):b.Assessed e:=by
 obtain⟨s,hs,rfl⟩:=QuotePanel.script a hk
 obtain⟨h₀,ht,_⟩:=QuotePanel.setup a
 refine Or.inr ⟨s,hs,fun _=>True,?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,trivial,fun l=>by omega,fun l=>by omega⟩
 · intro i hi;omega
 · intro t _ ht;omega
 · intro t _ ht;omega
 · exact fun _ v=>h.component v
 intro t v y hw _
 simp only[Evaluated,if_pos hu]
 exact h.fixed a hw f
theorem Observed.small(h:Observed b e)(a:b.well=true)
  (f:Small b.sheet.law.phase e):b.Assessed e:=by
 cases f with
 | front hf he=>exact h.minor (k:=1) a Dp Dp ⟨fun _=>he,by simp,by simp⟩
 | back hf he=>exact h.minor (k:=2) a Dp Dp ⟨by simp,fun _=>he,by simp⟩
 | proper hf he=>exact h.minor (k:=3) a Dp Dp ⟨by simp,by simp,fun _ _=>⟨hf,he⟩⟩
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
variable{b:QuotePanel}{e:Entry}{p:Tariff}{w:Span}{g h l v y r:ℕ}
def Tax.lowRate(f:Tax)(k:ℕ)(x:ℚ):=f.lowAt k*reciprocal (f.L₀*lowDegree x)/lowDegree x
def Tax.highRate(f:Tax)(x:ℚ):=f.high*reciprocal (f.L₂*x)/areaCost x
def Tax.graphCost(f:Tax)(x z:ℚ):=
 val f.g₁*x^2+val f.g₂*z^2+val f.g₃*(x*z)
def Tax.graphN(f:Tax)(g h:ℕ):=
 timesUp f.g₁ (timesUp g g)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp g h)
theorem Tax.low_bound(f:Tax)(k g:ℕ):
  val («over» (f.lowAt k*reciprocalN (f.L₀*lowDegreeN g)) (lowDegreeN g)) ≤ f.lowRate k (val g) := by
 unfold lowRate
 apply(le_div_iff₀ (lowDegree_pos _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
 apply le_trans (over_le _ _)
 rw[val_scale]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply reciprocalN_le
 rw[val_scale]
 exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)
theorem Tax.high_bound(f:Tax)(g:ℕ):
  val («over» (f.high*reciprocalN (f.L₂*g)) (areaCostN g)) ≤ f.highRate (val g) := by
 have hh:0<areaCost (val g):=by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have:=val_nn 1330000000
  positivity
 unfold highRate
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
 apply le_trans (over_le _ _)
 rw[val_scale]
 exact mul_le_mul_of_nonneg_left (reciprocalN_le (val_scale _ _).ge) (Nat.cast_nonneg _)
theorem Tax.graph_bound(f:Tax)(g h:ℕ):
  f.graphCost (val g) (val h)≤val (f.graphN g h):=by
 unfold graphCost graphN
 rw[val_add,val_add,sq,sq]
 exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem Tax.graph_price(f:Tax)(g h:ℕ)(hc:0<f.g₁)(hg:0<val g):
  val («over» unit (f.graphN g h)) ≤ 1 / f.graphCost (val g) (val h) := by
 have hh:0<f.graphCost (val g) (val h):=by
  unfold graphCost
  have h₀:=val_pos hc
  have h₁:=val_nn f.g₂
  have h₂:=val_nn f.g₃
  have h₃:=val_nn h
  positivity
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (f.graph_bound g h) (val_nn _))
 exact(over_le _ _).trans_eq val_unit
def Tariff.Sleeping(p:Tariff)(e:Entry):=
 ∀x≥e.G, ∀z≥e.J-e.G/2,0<reciprocal (p.tax.L₂*x) →
  ∀y≥0,(x^2*z/reciprocal (p.tax.L₂*x))^3≤y^4 →
   e.N≤val p.tax.d₁*x*z+val p.tax.d₂*y
theorem Tariff.Sleeping.ceiling(h₀:p.Sleeping e)(hn:e.N≤265)
  (hg:e.G≤val g)(hh:e.J-e.G/2≤val h)
  (hu:0<p.phase.recN g→(p.phase.argument g h)^3*unit≤y^4):
  e.N≤val (if 0<reciprocalN (p.tax.L₂*g) then min (265*unit)
   (timesUp p.tax.d₁ (timesUp g h)+timesUp p.tax.d₂ y) else 265*unit):=by
 have hl:e.N≤val (265*unit):=by rw[val_whole];norm_num;exact hn
 split
 next hp=>
  rw[val_min,val_add]
  refine le_min hl ?_
  have hx:=(val_pos hp).trans_le (p.phase.recN_bound _)
  have hy:=root_bound (hu hp)
  have ht:(val g^2*val h/reciprocal (p.phase.L₂*val g))^3≤val y^4:=
   (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
    (p.phase.argument_bound _ _ hp) _).trans hy
  apply le_trans (h₀ _ hg _ hh hx _ (val_nn y) ht)
  rw[mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
 exact hl
def offset (v : ℕ) := (unit+v+1)/2
def jetAt(x r:ℚ):ℚ:=
 if 16≤5*x*r then val 315000000*x else jetDegree x
theorem jetAt_pos{x:ℚ}(h:0<x)(r:ℚ):0<jetAt x r:=by
 unfold jetAt
 split
 · exact mul_pos (val_pos Dp) h
 exact jetDegree_pos h
theorem jetAt_min{x:ℚ}(h:0≤x)(r:ℚ):63/20*x≤jetAt x r:=by
 unfold jetAt
 split<;>norm_num[jetDegree,val,Certificate.rat,unit]<;>linarith only[h]
theorem jetAt_fee{x:ℚ}(h:0≤x)(r:ℚ):x≤jetAt x r*θ:=by
 have h₀:=jetAt_min h r
 norm_num[θ]
 linarith only[h,h₀]
theorem jetAt_bound(g r:ℕ):jetAt (val g) (val r)≤val (Tariff.jetAtN g r):=by
 have h:16≤5*val g*val r↔16*unit*unit≤5*g*r:=by
  rw[←Nat.cast_le (α:=ℚ)]
  norm_num[val,Certificate.rat,unit]
  constructor<;>intro hh<;>linarith only[hh]
 unfold jetAt Tariff.jetAtN
 simp only[h]
 split
 · exact le_timesUp _ _
 exact jetDegreeN_bound g
def inverseDegree(x r z:ℚ):=
 let t:=val 182300000*x
 max (max (jetAt x r) (2/r)) (max (t+1/r) (t/z+z/r))
theorem offset_bound(v:ℕ):1+val v≤2*val (offset v):=by
 have hle:unit+v≤2*offset v:=by unfold offset;omega
 have hq:=val_le.mpr hle
 rw[val_scale,val_add,val_unit] at hq
 norm_num at hq
 exact hq
theorem inverseDegree_bound(g v:ℕ)(hr:0<r):
  inverseDegree (val g) (val r) (val (offset v))≤val (Tariff.inv g r v):=by
 have hz:0<offset v:=by unfold offset unit;omega
 have ht:=le_timesUp 182300000 g
 have a:=div_over (2*unit) hr
 rw[val_whole] at a
 norm_num at a
 have b:=div_over unit hr
 rw[val_unit] at b
 unfold inverseDegree Tariff.inv
 rw[if_neg hr.ne',val_max,val_max,val_max,val_add,val_add]
 exact max_le_max (max_le_max (jetAt_bound g r) a)
  (max_le_max (add_le_add ht b) (add_le_add
   ((div_le_div_of_nonneg_right ht (val_nn _)).trans (div_over _ hz)) (div_over _ hr)))
def Tariff.Large(p:Tariff)(e:Entry):=
 ∀x≥e.G, ∀z≥1,1+val 119700000*x≤(2*z-1)^2 →
  p.Projected e (fun r=>inverseDegree x r z)
theorem Tariff.Large.bill(u:p.Large e)
  (hp:0<p.tax.C)(hn:0≤e.N)(hq:0≤e.Q)(hw:val w.start≤e.t)
  (hc:0<w.H)(hh:e.H≤val w.H)(hg:e.G≤val g)(hx:0<val g)
  (hv:(unit+timesUp 119700000 g)*unit≤v^2):
  val (p.project w.r (Tariff.inv g w.r v) w.H)*e.N≤e.Q:=by
 have hs:1+val 119700000*val g≤val v^2:=
  Step.large_bound (a:=⟨g,v,0⟩) (decide_eq_true hv)
 have h₀:=offset_bound v
 have h₁:1≤val v:=by
  have hh:=mul_nonneg (val_nn 119700000) hx.le
  nlinarith only[hh,hs,val_nn v]
 have h₂:1≤val (offset v):=by linarith only[h₀,h₁]
 have h₃:=hs.trans (pow_le_pow_left₀ (val_nn v)
  (show val v≤2*val (offset v)-1 by linarith only[h₀]) 2)
 apply(u _ hg _ h₂ h₃).bill hp hn hq hw hc hh
 intro ha
 have hr:0<w.r:=Nat.pos_of_ne_zero fun h=>ha.2.1.ne' (by rw[h,val_zero])
 refine⟨?_,inverseDegree_bound g v hr⟩
 exact(jetAt_pos hx _).trans_le ((le_max_left _ _).trans (le_max_left _ _))
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 31000
variable{b:QuotePanel}{e:Entry}{p:Tariff}{w:Span}{g h l v y r k:ℕ}
variable{t:Part}{P:ℕ→ Prop}
def face(k:ℕ):Dual.Family:=if k=9 then .base else if k=10 then .weak else
 if k=11 then .front else .full
structure Profile(p:Tariff) (e:Entry) (k:ℕ):Prop where
 first:9≤k
 last:k≤14
 kind:e.family=face k
 minDegree:val 15000000≤e.G
 low:k≤11→ ∀x≥e.G,e.G/2+p.tax.lowRate k x*e.N≤e.H
 cheap:k=9→e.N≤val 417619641
 plane:k=12→ ∀x≥e.G,e.G/2+p.tax.highRate x*e.N≤e.H
 graph:k=13→0<p.tax.g₁ ∧
  ∀x≥e.G, ∀z≥e.H-e.G/2,e.G/2+(1/p.tax.graphCost x z)*e.N≤e.H
 dormant:k=14→p.Sleeping e
 lowPaid:k≤11→ ∀x≥e.G,p.Projected e (fun _=>lowDegree x)
 properPaid:k=12→ ∀x≥e.G,p.Projected e (jetAt x)
 large:13≤k→p.Large e
theorem Profile.jet(u:Profile p e k)(a:w.Inside e)(ha:k≠9∧k≠11):
  e.g=e.G∧e.G≤val (if k=10 then w.g else w.G):=by
 by_cases hb:k=10
 · have hk:e.family= .weak:=u.kind.trans (by rw[hb];rfl)
   have he:e.g=e.G:=by simp[Entry.g,hk,Family.useG]
   rw[if_pos hb]
   exact⟨he,he.ge.trans a.g⟩
 have hk:e.family= .full:=u.kind.trans (by simp[face,ha.1,ha.2,hb])
 have he:e.sG=e.G:=by simp[Entry.sG,hk,Family.strongG]
 rw[if_neg hb]
 exact⟨by simp[Entry.g,hk,Family.useG],he.ge.trans a.G⟩
theorem Profile.front(u:Profile p e k)(a:w.Inside e)(ha:k≠9):
  e.h=e.H∧e.H≤val (if k=10 then w.h else if k=11 then w.J else w.H):=by
 by_cases hb:k=10
 · have hk:e.family= .weak:=u.kind.trans (by rw[hb];rfl)
   have he:e.h=e.H:=by simp[Entry.h,hk,Family.useH]
   rw[if_pos hb]
   exact⟨he,he.ge.trans a.h⟩
 rw[if_neg hb]
 have aux:e.h=e.H∧e.sH=e.H:=by
  have ht:=u.kind
  unfold face at ht
  rw[if_neg ha,if_neg hb] at ht
  split at ht<;>simp[Entry.h,Entry.sH,ht,Family.useH,Family.strongH]
 have hh:=aux.2.ge.trans a.H
 rw[u.kind] at hh
 by_cases hc:k=11 <;>
  simpa[face,ha,hb,hc] using And.intro aux.1 hh
theorem Profile.back(u:Profile p e k)(a:w.Inside e)(ha:12≤k):
  e.J≤val w.J:=by
 have hk:e.family= .full:=u.kind.trans (by
  simp only[face];split_ifs<;>first | rfl | omega)
 have he:e.sJ=e.J:=by simp[Entry.sJ,hk,Family.strongJ]
 exact he.ge.trans a.J
theorem Profile.cap(u:Profile p e k)(a:w.Inside e)(lo:e.G/2≤e.H):
  e.G≤val (w.cap k):=by
 have twice {d:ℕ} (hh:e.H≤val d):e.G≤val (2*d):=by
  rw[val_scale];norm_num;linarith only[lo,hh]
 unfold Span.cap
 split
 · exact twice a.front
 next h=>
  have hh:=(u.front a h).2
  have hv:=u.jet a
  split
  next ht=>simpa only[if_pos ht] using (hv ⟨h,by omega⟩).2
  next ht=>
   rw[if_neg ht] at hh
   split
   next hc=>
    rw[if_pos hc] at hh
    exact twice hh
   next hc=>
    rw[if_neg hc] at hh
    rw[val_min]
    exact le_min (by simpa only[if_neg ht] using (hv ⟨h,hc⟩).2) (twice hh)
theorem Profile.paid(u:Profile p e k)(a:w.Inside e)(hn:0≤e.N)(hq:0≤e.Q)
  (lo:e.G/2≤e.H)(hp:0<p.tax.C)(hg:e.G≤val g)
  (legal:p.roots w k l g v y=true):
  val (numbers p w k l g v y).q*e.N≤e.Q:=by
 have ht:0<e.G:=(val_pos (by decide:0<15000000)).trans_le u.minDegree
 have hc:0<e.H:=(half_pos ht).trans_le lo
 have pos {n:ℕ} (he:e.H≤val n):0<n:=
  Nat.pos_of_ne_zero fun h=>(hc.trans_le he).ne' (by rw[h,val_zero])
 have hx:0<val g:=ht.trans_le hg
 unfold numbers
 dsimp only
 split
 next hw=>
  apply(u.lowPaid hw _ hg).bill hp hn hq a.left (pos a.front) a.front
  exact fun _=>⟨lowDegree_pos _,lowDegreeN_bound g⟩
 next hw=>
  have hh:=(u.front a (by omega)).2
  rw[if_neg (by omega:k≠10),if_neg (by omega:k≠11)] at hh
  by_cases he:k=12
  · simp only[if_pos he]
    apply(u.properPaid he _ hg).bill hp hn hq a.left (pos hh) hh
    exact fun _=>⟨jetAt_pos hx _,jetAt_bound g _⟩
  have hr:13≤k:=by omega
  simp only[Tariff.roots,decide_eq_true_eq] at legal
  simp only[if_neg he]
  exact(u.large hr).bill hp hn hq a.left (pos hh) hh hg hx (legal.1 hr)
theorem Profile.height(u:Profile p e k)(a:w.Inside e):
  e.H≤val (numbers p w k l g v y).cap:=by
 by_cases ht:k=9
 · simp only[numbers,if_pos (show k≤11 by omega),if_pos ht];exact a.front
 have hh:=(u.front a ht).2
 by_cases he:k=10
 · rw[if_pos he] at hh
   simp only[numbers,if_pos (show k≤11 by omega),if_neg ht,if_pos he,val_min]
   exact le_min a.front hh
 rw[if_neg he] at hh
 unfold numbers
 dsimp only
 split
 · simpa only[if_neg ht,if_neg he] using hh
 next h=>simpa only[if_neg (by omega:k≠11)] using hh
theorem Profile.count(u:Profile p e k)(a:w.Inside e)(hn:e.N≤265)
  (hl:val l≤e.G)(hg:e.G≤val g)(hs:e.G/2≤e.J)
  (legal:p.roots w k l g v y=true):e.N≤val (numbers p w k l g v y).top:=by
 have ht:e.N≤val (265*unit):=by rw[val_whole];norm_num;exact hn
 by_cases hq:k=14
 · have hh:=(floor_half hl hs (u.back a (by omega))).2
   simp only[Tariff.roots,decide_eq_true_eq] at legal
   have h:=(u.dormant hq).ceiling hn hg hh (y:=y) (legal.2 hq)
   simpa only[numbers,if_neg (show ¬14≤11 by decide),hq,true_and] using h
 by_cases he:k=9
 · simp only[numbers,if_pos (show k≤11 by omega),if_pos he]
   exact u.cheap he
 unfold numbers
 dsimp only
 split<;>simp only[he,hq,false_and,if_false]<;>exact ht
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 31000
variable{b:QuotePanel}{e:Entry}{p:Tariff}{w:Span}{g h l v y r k:ℕ}
variable{t:Part}{P:ℕ→ Prop}
theorem Profile.cost(u:Profile p e k)(a:w.Inside e)(hn:0≤e.N)
  (hl:val l≤e.G)(hg:e.G≤val g)(hs:e.G/2≤e.H):
  e.G/2+val (numbers p w k l g v y).charge*e.N≤e.H:=by
 have aux {q:ℕ} {x:ℚ} (h:val q≤x) (he:e.G/2+x*e.N≤e.H):
   e.G/2+val q*e.N≤e.H:=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hn)).trans he
 unfold numbers
 dsimp only
 split
 next hw=>exact aux (p.tax.low_bound k g) (u.low hw _ hg)
 next hw=>
  split
  next ha=>exact aux (p.tax.high_bound g) (u.plane ha _ hg)
  split
  next ht=>
   obtain⟨hp,hb⟩:=u.graph ht
   have hh:=(u.front a (by omega)).2
   rw[if_neg (by omega:k≠10),if_neg (by omega:k≠11)] at hh
   have hx:=((val_pos (by decide:0<15000000)).trans_le u.minDegree).trans_le hg
   exact aux (p.tax.graph_price g _ hp hx) (hb _ hg _ (floor_half hl hs hh).2)
  simpa using hs
theorem Observed.direct(h:Observed b e)(a:b.well=true)
  (u:Profile b.sheet.law e k)(ht:t.Holds b.sheet k P e)
  (legal:b.sheet.legal t k v y=true):Evaluated b.sheet t k v y e:=by
 let w:=b.sheet.window t
 have hw:w.Inside e:=h.window ht
 have hk:=u.first
 have h₀:¬ k≤3:=by omega
 have h₁:¬ k<9:=by omega
 have hg:e.G≤val (b.sheet.top t k):=by
  unfold Sheet.top
  rw[val_min]
  exact le_min (ht.far hk) (u.cap hw h.low)
 simp only[Sheet.legal,if_neg h₀,if_neg h₁] at legal
 simp only[Evaluated,if_neg h₀,if_neg h₁]
 exact⟨u.paid hw h.count h.debit h.low (QuotePanel.setup a).2.2.2 hg legal,
  ht.near hk,u.height hw,u.count hw h.ceiling (ht.near hk) hg h.half legal,
  u.cost hw h.count (ht.near hk) hg h.low,u.jet hw,u.front hw⟩
theorem Observed.profile(h:Observed b e)(a:b.well=true)
  (u:Profile b.sheet.law e k):b.Assessed e:=by
 have hk:=u.first
 have hl:=u.last
 have hmem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hs,rfl⟩:=QuotePanel.script a hmem
 obtain⟨h₀,ht,_⟩:=QuotePanel.setup a
 refine Or.inr ⟨s,hs,fun _=>True,?_,?_,?_,?_,?_,?_⟩
 · have hc:=(h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
   have hh:e.G≤val (2*(b.sheet.row b.sheet.n).C):=by
    rw[val_scale];norm_num;linarith only[hc,h.low]
   exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,trivial,fun _=>u.minDegree,fun _=>hh⟩
 · intro i _ h';omega
 · exact fun _ v _=>u.cap (h.window v) h.low
 · intro t _ _ ht;omega
 · exact fun _ v=>h.component v
 exact fun _ _ _ hw he=>h.direct a u hw he
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable{a:Bounds}{p:Tariff}{A z tick U v n C i:ℕ}{r d:ℚ}
def axisCost(A z:ℚ)(tick:ℕ)(r d:ℚ):=A*r/d+z*r*max 0 (d-tick)
theorem supportLine{a x t b:ℚ}(h:(x+t*b)^2≤4*a*b)(hb:0≤b)
  (ha:0≤a)(hr:0<r)(hd:0<d):x*r≤a*r/d+b*r*max 0 (d-t):=by
 have hu:(x+t*b)*d≤a+b*d^2:=by
  by_cases hz:a=0
  · rw[hz] at h ⊢
    have h₀:x+t*b≤0:=by nlinarith only[h]
    exact(mul_nonpos_of_nonpos_of_nonneg h₀ hd.le).trans (by positivity)
  by_contra! hlt
  have hp:=mul_pos (mul_pos (by norm_num:(0:ℚ) <4) (lt_of_le_of_ne ha (Ne.symm hz))) (sub_pos.mpr hlt)
  linarith only[hp,mul_le_mul_of_nonneg_right h (sq_nonneg d),
   sq_nonneg ((x+t*b)*d-2*a)]
 have hz:x≤a/d+b*max 0 (d-t):=by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
   (le_max_right (0:ℚ) (d-t)) hb))
  field_simp
  linarith only[hu]
 rw[←div_mul_eq_mul_div]
 linarith only[mul_le_mul_of_nonneg_right hz hr.le]
theorem endLine{a b t c:ℚ}(hb:0≤b)(hc:0<c)
  (hr:0<r)(hd:0<d)(he:d*r≤c)(hz:b*c^2≤a*r^2):
  a*r*r/c+b*(c-t*r)≤a*r/d+b*r*max 0 (d-t):=by
 have h₁:b*d*c≤a*r:=by
  apply le_of_mul_le_mul_right _ hr
  linarith only[hz,mul_le_mul_of_nonneg_left he (mul_nonneg hb hc.le)]
 apply le_trans _ (add_le_add le_rfl
  (mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-t)) (mul_nonneg hb hr.le)))
 field_simp
 linarith only[mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁)]
theorem clampSub{a b:ℕ}{x y:ℚ}(hx:val a≤x)(hy:y≤val b):
  val ((a-b)/unit)≤ max 0 ((x-y)/unit):=by
 have h:=floor_div (a-b) unit
 have k:val ((a-b)/unit)≤val (a-b)/unit:=by
  unfold val rat
  exact div_le_div_of_nonneg_right h unit_q.le
 refine k.trans ?_
 rw[val_ramp]
 rcases le_total 0 (val a-val b) with u|u
 · rw[max_eq_right u]
   exact le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub hx hy) unit_q.le)
 rw[max_eq_left u,zero_div]
 exact le_max_left _ _
theorem stripEndpoint(ha:z*C*C≤A*n*n)(ht:n*tick≤C)(hc:0<C)
  (hr:0<val n)(hd:0<d)(he:d*val n≤val C):
  val ((A*n*n/C+z*(C-n*tick)-U*n)/unit) ≤
   max 0 (axisCost (val A) (val z) tick (val n) d-val U*val n):=by
 have hz:val z*(val C)^2≤val A*(val n)^2:=by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr ha
  push_cast at hh
  unfold val rat unit
  linarith only[hh]
 have hw:=endLine (t:=(tick:ℚ)) (val_nn z) (val_pos hc) hr hd he hz
 have hx:=floor_div (A*n*n) C
 push_cast at hx
 have ht':=Nat.cast_sub (R:=ℚ) ht
 have hh:val (A*n*n/C+z*(C-n*tick)) ≤
   (val A*val n*val n/val C+val z*(val C-tick*val n))*unit:=by
  unfold val rat unit
  rw[Nat.cast_add,Nat.cast_mul,ht',Nat.cast_mul]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add hx le_rfl) (by norm_num:(0:ℚ)≤100000000))
  exact le_of_eq (by ring)
 have hu:val U*val n*unit=val (U*n):=by unfold val rat unit;push_cast;ring
 apply le_trans (clampSub hh hu.le)
 rw[←sub_mul,mul_div_cancel_right₀ _ unit_q.ne']
 exact max_le_max le_rfl (sub_le_sub hw le_rfl)
theorem stripTangent(hv:v^2≤4*A*z)(hr:0<val n)(hd:0<d):
  val ((v-z*tick-U)*n/unit) ≤
   max 0 (axisCost (val A) (val z) tick (val n) d-val U*val n):=by
 have hh:(val v-tick*val z+tick*val z)^2≤4*val A*val z:=by
  rw[sub_add_cancel]
  have h:=Nat.cast_le (α:=ℚ) |>.mpr hv
  push_cast at h
  unfold val rat unit
  linarith only[h]
 have ht:=supportLine hh (val_nn z) (val_nn A) hr hd
 rcases le_total v (z*tick+U) with h|h
 · rw[Nat.sub_sub,Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,val_zero]
   exact le_max_left _ _
 rw[Nat.sub_sub]
 apply le_trans (times_le (v-(z*tick+U)) n)
 rw[val_sub h,val_add,mul_comm z tick,val_scale]
 apply le_max_of_le_right
 unfold axisCost
 linarith only[ht]
theorem stripPrice(hc:0<p.tax.C)(hr:0<val n)(hd:0<d)(he:d*val n≤val p.tax.C)
  (ht:n*a.tick≤p.tax.C)(hv:v^2≤4*p.tax.A i*a.z):
  val (p.stripCharge a n i v)≤ max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick (val n) d -
    val (p.tax.U i)*val n):=by
 unfold Tariff.stripCharge
 dsimp only
 split
 · exact stripEndpoint (by assumption) ht hc hr hd he
 exact stripTangent hv hr hd
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable{a:Bounds}{p:Tariff}{C n i t:ℕ}{d:ℚ}
def Bounds.square(a:Bounds):=(a.root+a.tick*a.z)^2≤4*52152*a.z*unit
def Bounds.base(a:Bounds)(C n:ℕ):=
 let t:=times a.root n
 if a.z*C*C≤52152*n*n*unit∧28*n≤C then
   max t («over» (times (52152*n) n) C+times a.z (C-28*n)) else t
theorem wholeBase(a:Bounds)(hs:a.square)(ht:a.tick≤28)
  (hc:0<C)(hr:0<val n)(hd:0<d)(he:d*val n≤val C):
  val (a.base C n)≤axisCost 52152 (val a.z) a.tick (val n) d:=by
 have hh:(val a.root+a.tick*val a.z)^2≤4*52152*val a.z:=by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
  push_cast at hh
  unfold val rat unit
  unfold unit at hh
  norm_num at hh ⊢
  field_simp
  linarith only[hh]
 have h₀:=(times_le _ _).trans (supportLine hh (val_nn a.z) (by norm_num) hr hd)
 unfold Bounds.base
 dsimp only
 split
 next h=>
  rw[val_max,val_add]
  apply max_le h₀
  have hz:val a.z*(val C)^2≤52152*(val n)^2:=by
   have hv:=Nat.cast_le (α:=ℚ) |>.mpr h.1
   unfold unit at hv
   push_cast at hv
   unfold val rat unit
   linarith only[hv]
  apply le_trans _ (endLine (t:=a.tick) (val_nn a.z) (val_pos hc) hr hd he hz)
  apply add_le_add
  · apply le_trans (over_div _ hc)
    apply div_le_div_of_nonneg_right _ (val_nn _)
    have hh:=times_le (52152*n) n
    rw[val_scale] at hh
    norm_num at hh
    exact hh
  have hu:=times_le a.z (C-28*n)
  rw[val_sub h.2,val_scale] at hu
  apply hu.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hr.le)) (val_nn _)
 exact h₀
def Tax.lossAt(f:Tax)(r:ℚ):=
 if f.L≤68998∧f.C≤1960000000 then min (val f.loss) (max 0 (209/10-280*r))
 else val f.loss
def Tax.lossN(f:Tax)(n:ℕ):=
 if f.L≤68998∧f.C≤1960000000 then min f.loss (2090000000-280*n) else f.loss
theorem Tax.lossN_val(f:Tax)(n:ℕ):val (f.lossN n)=f.lossAt (val n):=by
 unfold lossN lossAt
 split
 · rw[val_min,val_ramp,val_scale]
   norm_num[val,unit,rat]
 rfl
def Tariff.support(p:Tariff)(a:Bounds)(i:ℕ)(r d:ℚ):=
 max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick r d-val (p.tax.U i)*r)
def Tariff.lower(p:Tariff)(a:Bounds)(i:ℕ)(r d:ℚ):=
 val p.tax.axis*max (min (p.support a 0 r d) (p.support a i r d))
  (max 0 (axisCost 52152 (val a.z) a.tick r d-p.tax.lossAt r*r))
def Tariff.more(p:Tariff)(a:Bounds)(n i t:ℕ):=
 if a.z=0 then 0 else
  let y:=if i=0 then 0 else min (p.stripCharge a n 0 a.first) (p.stripCharge a n i t)
  times p.tax.axis (max y (a.base p.tax.C n-timesUp (p.tax.lossN n) n))
def Safe(p:Tariff)(a:Bounds)(n i t:ℕ):=
 i=0∨(i≤10∧a.first^2≤4*p.tax.A 0*a.z∧t^2≤4*p.tax.A i*a.z ∧
  n*a.tick≤p.tax.C)
theorem Tariff.more_bound(hs:a.square)(ht:a.tick≤28)(hc:0<p.tax.C)
  (hr:0<val n)(hd:0<d)(he:d*val n≤val p.tax.C)(ok:Safe p a n i t):
  val (p.more a n i t)≤p.lower a (max 1 i) (val n) d:=by
 unfold more lower
 split
 · rw[val_zero]
   exact mul_nonneg (val_nn _) ((le_max_left _ _).trans (le_max_right _ _))
 dsimp only
 apply le_trans (times_le _ _)
 apply mul_le_mul_of_nonneg_left _ (val_nn _)
 rw[val_max,val_ramp]
 apply max_le_max
 · split
   · rw[val_zero]
     exact le_min (le_max_left _ _) (le_max_left _ _)
   next h=>
    obtain⟨_,h₁,h₂,h₃⟩:=ok.resolve_left h
    rw[val_min,max_eq_right (Nat.pos_of_ne_zero h:1≤ i)]
    exact min_le_min (stripPrice hc hr hd he h₃ h₁) (stripPrice hc hr hd he h₃ h₂)
 apply max_le_max le_rfl
 rw[←Tax.lossN_val]
 exact sub_le_sub (wholeBase a hs ht hc hr hd he) (le_timesUp _ _)
def Tariff.AxisPaid(p:Tariff)(a:Bounds)(e:Entry):=
 ∀r,OpenAt e r→ ∀i,1≤ i→i≤10→ ∀u,(∀d,0<d→d*r≤val p.tax.C→u≤p.lower a i r d) →
  p.receipt u r*e.N≤e.Q
theorem Tariff.AxisPaid.pay{e:Entry}{w:Span}
  (ha:p.AxisPaid a e)(hs:a.square)(ht:a.tick≤28)(hc:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)(hw:val w.start≤e.t)(ok:Safe p a w.r i t):
  val (p.axisPrice w a i t).q*e.N≤e.Q:=by
 change val (p.pay w.r (p.more a w.r i t))*e.N≤e.Q
 rcases Nat.eq_zero_or_pos w.r with he|hr
 · rw[he];simp[Tariff.pay,hq]
 have hi:i≤10:=ok.elim (fun h=>by omega) (fun h=>h.1)
 have h:=ha _ (Span.live hw hr) _ (le_max_left 1 i) (max_le Dp hi) _ (fun _ hd he=>
  Tariff.more_bound hs ht hc (val_pos hr) hd he ok)
 apply le_trans _ h
 apply mul_le_mul_of_nonneg_right _ hn
 unfold Tariff.pay Tariff.receipt
 rw[if_neg hr.ne',val_min,val_max]
 exact min_le_min (Tariff.limit_bound p w.r)
  (max_le_max (Phase.cartN_le (P:=p.phase) hc hr) le_rfl)
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 28500
variable{a c:Bounds}{p:Tariff}{e:Entry}{x y z:ℕ}{F:ℕ→Bounds}
def Bounds.coarser(a c:Bounds):=
 a.mode=c.mode∧a.G≤c.G∧a.H≤c.H∧a.J≤c.J∧a.g≤c.g∧a.h≤c.h ∧
 a.j≤c.j∧a.z≤c.z∧c.tick≤a.tick∧c.fee≤a.fee
instance (a c:Bounds):Decidable (a.coarser c):=by unfold Bounds.coarser;infer_instance
def Bounds.ready(a:Bounds):=
 a.square∧a.tick≤28∧a.mode≤3
instance (a:Bounds):Decidable a.ready:=by unfold Bounds.ready Bounds.square;infer_instance
def inspect(F:ℕ→Bounds):ℕ→ℕ→Bool
 | 0,_=>false
 | n+1,x=>
  let a:=F x
  decide a.ready && (decide (a.l=0) ||
   (decide (a.coarser (F a.l)∧a.coarser (F a.r)) &&
   inspect F n a.l && inspect F n a.r))
inductive Path(F:ℕ→Bounds) (x:ℕ):ℕ→ Prop
 | leaf (h:(F x).l=0):Path F x x
 | left {y:ℕ} (h:(F y).l≠0) (c:Path F x (F y).l):Path F x y
 | right {y:ℕ} (h:(F y).l≠0) (c:Path F x (F y).r):Path F x y
theorem Path.split(h:Path F x y)(hy:(F y).l≠0):
  Path F x (F y).l∨Path F x (F y).r:=by
 cases h with
 | leaf h=>contradiction
 | left _ hc=>exact Or.inl hc
 | right _ hc=>exact Or.inr hc
theorem Bounds.coarser.trans{b:Bounds}(h:a.coarser b)(g:b.coarser c):
  a.coarser c:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩:=h
 obtain⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉⟩:=g
 exact⟨h₀.trans g₀,h₁.trans g₁,h₂.trans g₂,h₃.trans g₃,h₄.trans g₄,h₅.trans g₅,h₆.trans g₆,
  h₇.trans g₇,g₈.trans h₈,g₉.trans h₉⟩
def ValidPath(F:ℕ→Bounds)(x y:ℕ):=Path F x y∧ ∃n,inspect F n y=true
theorem ValidPath.leftOrRight(h:ValidPath F x y)(hy:(F y).l≠0):
  ValidPath F x (F y).l∨ValidPath F x (F y).r:=by
 obtain⟨u,n,s⟩:=h
 cases n with
 | zero=>simp[inspect] at s
 | succ n=>
  simp only[inspect,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at s
  obtain⟨⟨_,hl⟩,hr⟩:=s.2.resolve_left hy
  exact(u.split hy).imp (fun t=>⟨t,n,hl⟩) (fun t=>⟨t,n,hr⟩)
theorem inspect.traces{n:ℕ}(h:inspect F n y=true)(u:Path F x y):
  (F y).ready∧(F y).coarser (F x):=by
 induction n generalizing y with
 | zero=>simp[inspect] at h
 | succ n ih=>
  simp only[inspect,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine⟨h.1,?_⟩
  cases u with
  | leaf=>exact⟨rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | left hn hu=>
   obtain⟨⟨⟨ha,_⟩,hl⟩,_⟩:=h.2.resolve_left hn
   exact ha.trans (ih hl hu).2
  | right hn hu=>
   obtain⟨⟨⟨_,hb⟩,_⟩,hr⟩:=h.2.resolve_left hn
   exact hb.trans (ih hr hu).2
theorem ValidPath.traces(h:ValidPath F x y):(F y).ready∧(F y).coarser (F x):=by
 obtain⟨u,n,s⟩:=h
 exact inspect.traces s u
theorem Bounds.coarser.cost(h:a.coarser c)(A r d:ℚ)(hr:0≤r):
  axisCost A (val a.z) a.tick r d≤axisCost A (val c.z) c.tick r d:=by
 obtain⟨_,_,_,_,_,_,_,hz,ht,_⟩:=h
 exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right (val_le.mpr hz) hr)
  (max_le_max le_rfl (sub_le_sub le_rfl (Nat.cast_le.mpr ht)))
  (le_max_left _ _) (mul_nonneg (val_nn _) hr))
theorem Bounds.coarser.lower(h:a.coarser c)(r d:ℚ)(i:ℕ)(hr:0≤r):
  p.lower a i r d≤p.lower c i r d:=by
 have hs (j:ℕ):p.support a j r d≤p.support c j r d:=
  max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl)
 exact mul_le_mul_of_nonneg_left (max_le_max (min_le_min (hs _) (hs _))
  (max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl))) (val_nn _)
def Bounds.family(a:Bounds):Dual.Family:=
 if a.mode=3 then .full else if a.mode=2 then .weak else if a.mode=1 then .front else .base
structure PricedAxis(p:Tariff) (a:Bounds) (e:Entry):Prop where
 kind:e.family=a.family
 limit:e.N≤val a.fee
 degree:val a.G≤e.G
 height:val a.H≤e.H
 other:val a.J≤e.J
 base:val a.g*e.N≤e.G
 front:val a.h*e.N≤e.H
 reverse:val a.j*e.N≤e.J
 paid:a.z≠0→p.AxisPaid a e
theorem PricedAxis.parent(h:PricedAxis p c e)(hn:0≤e.N)(hu:a.coarser c):
  PricedAxis p a e:=by
 have hl:=hu
 obtain⟨he,hG,hH,hJ,hg,hh,hj,_,_,hf⟩:=hu
 refine⟨h.kind.trans (by unfold Bounds.family;rw[he]),h.limit.trans (val_le.mpr hf),
  (val_le.mpr hG).trans h.degree,(val_le.mpr hH).trans h.height,(val_le.mpr hJ).trans h.other,
  (mul_le_mul_of_nonneg_right (val_le.mpr hg) hn).trans h.base,
  (mul_le_mul_of_nonneg_right (val_le.mpr hh) hn).trans h.front,
  (mul_le_mul_of_nonneg_right (val_le.mpr hj) hn).trans h.reverse,?_⟩
 intro hz r hr i h₀ hi u hq
 have hz':c.z≠0:=by
  have he:=hl.2.2.2.2.2.2.2.1
  omega
 exact h.paid hz' r hr i h₀ hi u fun d hd hx=>(hq d hd hx).trans (hl.lower r d i hr.2.1.le)
end
end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 3400000
set_option maxRecDepth 31000
def firstTag(k:ℕ):=if k=4 then 0 else if k=5 then 9 else if k=6 then 422 else 605
structure Licensed(F:ℕ→Bounds):Prop where
 a:inspect F 16 0=true
 b:inspect F 16 9=true
 c:inspect F 16 422=true
 d:inspect F 16 605=true
theorem Licensed.atStart{F:ℕ→Bounds}(u:Licensed F)(k:ℕ):
  inspect F 16 (firstTag k)=true:=by
 unfold firstTag
 split
 · exact u.a
 split
 · exact u.b
 split
 · exact u.c
 exact u.d
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable{a:Bounds}{p:Tariff}{e:Entry}{b:QuotePanel}{w:Span}{k i x v y:ℕ}
theorem PricedAxis.possible(u:PricedAxis p a e)(hw:w.Inside e):
  a.possible w=true:=by
 have h:=u.kind
 unfold Bounds.family at h
 have G:=hw.G
 have H:=hw.H
 have J:=hw.J
 have g:=hw.g
 have f:=hw.h
 have back:=val_le.mp (u.other.trans hw.back)
 unfold Bounds.possible
 split
 next h₃=>
  rw[if_pos h₃] at h
  simp only[Entry.sG,Entry.sH,Entry.sJ,h,Family.strongG,Family.strongH,Family.strongJ,if_true,reduceCtorEq,if_false] at G H J
  exact decide_eq_true ⟨val_le.mp (u.degree.trans G),val_le.mp (u.height.trans H),val_le.mp (u.other.trans J)⟩
 next h₃=>
  rw[if_neg h₃] at h
  split
  next h₂=>
   rw[if_pos h₂] at h
   simp only[Entry.g,Entry.h,h,Family.useG,Family.useH,if_true] at g f
   exact decide_eq_true ⟨val_le.mp (u.degree.trans g),val_le.mp (u.height.trans f),back⟩
  next h₂=>
   rw[if_neg h₂] at h
   split
   next h₁=>
    rw[if_pos h₁] at h
    simp only[Entry.sH,h,Family.strongH,if_true] at H
    exact decide_eq_true ⟨val_le.mp (u.height.trans H),back⟩
   exact decide_eq_true ⟨val_le.mp (u.height.trans hw.front),back⟩
theorem PricedAxis.jet(u:PricedAxis p a e)(hs:a.ready)
  (hw:w.Inside e)(ha:2≤a.mode):
  e.g=e.G∧e.G≤val (if a.mode=2 then w.g else w.G):=by
 have hi:=hs.2.2
 by_cases he:a.mode=2
 · have h:=u.kind.trans (show a.family=.weak by unfold Bounds.family;rw[he];rfl)
   have hg:e.g=e.G:=by simp[Entry.g,h,Family.useG]
   rw[if_pos he]
   exact⟨hg,hg.ge.trans hw.g⟩
 have h:=u.kind.trans (show a.family=.full by
  unfold Bounds.family;rw[show a.mode=3 by omega];rfl)
 have hg:e.sG=e.G:=by simp[Entry.sG,h,Family.strongG]
 rw[if_neg he]
 exact⟨by simp[Entry.g,h,Family.useG],hg.ge.trans hw.G⟩
theorem PricedAxis.frontCap(u:PricedAxis p a e)(hs:a.ready)
  (hw:w.Inside e)(ha:a.mode≠0):
  e.h=e.H∧e.H≤val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H):=by
 have hi:=hs.2.2
 by_cases he:a.mode=2
 · have h:=u.kind.trans (show a.family=.weak by unfold Bounds.family;rw[he];rfl)
   have hg:e.h=e.H:=by simp[Entry.h,h,Family.useH]
   rw[if_pos he]
   exact⟨hg,hg.ge.trans hw.h⟩
 have h:e.family=.front∨e.family=.full:=by
  rcases show a.mode=1∨a.mode=3 by omega with hh|hh
  · exact Or.inl (u.kind.trans (by unfold Bounds.family;rw[hh];rfl))
  exact Or.inr (u.kind.trans (by unfold Bounds.family;rw[hh];rfl))
 have hh:e.h=e.H∧e.sH=e.H:=by
  rcases h with h|h<;>simp[Entry.h,Entry.sH,h,Family.strongH,Family.useH]
 rw[if_neg he]
 have hcap:=hh.2.ge.trans hw.H
 rw[u.kind] at hcap
 rcases show a.mode=1∨a.mode=3 by omega with ha'|ha' <;>
  simpa[Bounds.family,ha'] using And.intro hh.1 hcap
def QuotePanel.indexed(b:QuotePanel):=
 b.scripts.all (fun s=>decide (3<s.kind→s.kind<9→s.first=firstTag s.kind))
theorem Observed.axes(h:Observed b e)(ha:b.well=true)
  (hs:Licensed b.sheet.book)(hd:b.indexed=true)
  (hk:4≤k)(hu:k≤7)(route:Path b.sheet.book x (firstTag k))
  (u:PricedAxis b.sheet.law (b.sheet.book x) e):b.Assessed e:=by
 have mem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hm,rfl⟩:=QuotePanel.script ha mem
 have hf:s.first=firstTag s.kind:=(of_decide_eq_true
  (List.all_eq_true.mp hd s hm)) hk (by omega)
 obtain⟨h₀,ht,_,hc⟩:=QuotePanel.setup ha
 let P:=ValidPath b.sheet.book x
 have beginPath:P s.first:=by rw[hf];exact⟨route,16,hs.atStart _⟩
 have hb (i:ℕ) (hi:P i):(b.sheet.book i).ready∧PricedAxis b.sheet.law (b.sheet.book i) e:=
  ⟨hi.traces.1,u.parent h.count hi.traces.2⟩
 refine Or.inr ⟨s,hm,P,?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,beginPath,fun l=>by omega,fun l=>by omega⟩
 · exact fun i _ _ hi=>hi.leftOrRight
 · intro t _ ht;omega
 · exact fun t v _ _=>(hb _ v.path).2.possible (h.window v)
 · exact fun _ v=>h.component v
 intro t v y hv hl
 have h₁:¬ s.kind≤3:=by omega
 have h₂:s.kind<9:=by omega
 simp only[Evaluated,if_neg h₁,if_pos h₂]
 simp only[Sheet.legal,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
 have ok:Safe b.sheet.law (b.sheet.book t.tag) (b.sheet.window t).r (v%16) (v/16):=
  hl.imp (fun c=>c.1) (fun c=>c.2)
 obtain⟨hr,he⟩:=hb _ hv.path
 refine⟨?_,he.limit,he.degree,
  he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.window hv),he.frontCap hr (h.window hv)⟩
 by_cases hz:(b.sheet.book t.tag).z=0
 · simp only[Tariff.axisPrice,if_pos hz]
   exact h.plain.local (w:=b.sheet.window t) hc h.count h.debit hv.before (fun _=>val_zero.le)
 exact(he.paid hz).pay hr.1 hr.2.1 hc h.count h.debit hv.before ok
end
section
variable{b:QuotePanel}{e:Entry}
inductive Item(b:QuotePanel) (e:Entry):Prop where
 | free (ht:e.t=val b.stop)
 | small (hs:Small b.sheet.law.phase e)
 | curve {k:ℕ} (hp:Profile b.sheet.law e k)
 | axis {k x:ℕ} (hk:4≤k) (hu:k≤7)
   (route:Path b.sheet.book x (firstTag k))
   (bound:PricedAxis b.sheet.law (b.sheet.book x) e)
theorem Item.assessed(u:Item b e)(o:Observed b e)(a:b.well=true)
  (l:Licensed b.sheet.book)(i:b.indexed=true):b.Assessed e:=by
 cases u with
 | free t=>exact o.last a t
 | small h=>exact o.small a h
 | curve h=>exact o.profile a h
 | axis hk hu route bound=>exact o.axes a l i hk hu route bound
end
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option linter.all false
set_option Elab.async false
namespace SparseAxisBook1
def read (bits packet i : Nat) : Nat :=
  (packet >>> (i*bits)) % (1 <<< bits)
private def pop64 (x : Nat) : Nat :=
  let a := x-((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56) % 256
def atIndex (n default slope offset down width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    if mask.testBit j then
      let rank := read reg ranks block+pop64 (mask % (1 <<< j))
      slope*i+offset+read width data rank-down
    else default
  else 0
def flagIndex (n default slope offset down flags i : Nat) : Nat :=
  if i<n then
    if flags.testBit i then slope*i+offset-down else default
  else 0
def runIndex (n width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    let rank := read reg ranks block+pop64 (mask % (1 <<< (j+1)))
    read width data (rank-1)
  else 0
def tagIndex (n width reg tags ranks data : Nat) (a b c : Nat → Nat) (i : Nat) : Nat :=
  if i<n then
    let group := i/32
    let j := i%32
    let bits := read 64 tags group
    let tag := read 2 bits j
    if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
      let extras := (bits &&& (bits >>> 1)) &&& 0x5555555555555555
      let rank := read reg ranks group+pop64 (extras % (1 <<< (2*j)))
      read width data rank
  else 0
end SparseAxisBook1
namespace PackedRepeatAxisBook1
def p0 : Nat := 0xd5c391e0d54391b0d4949170d2e59120d2e590d0d2e49090d2c39060d2349020d1948fe0b9a98f50cfa58f00cfa58eb0cfb48e70cf348e30cec48df0bdf98d607d5b8cb0cd448c70cce48c30cc738c00cb948bc0cb748b80a28a8ae0a28a8a40ca048a00c96489c0a28a8920c86488e0c81488a0c7938870c7048830c5e587e0c5f487a0c5948760c5048720c43486e0c41486a0c3648660c3048620c29385f0c21485b0c1938580c1048540bbf784d0bf558480bf648440bbf683e0be9483a0be138370bc068310bd2482d0bc158280bc248240a28981b0bb2481709c1980e0ba3480a0b6178030b6167fd0b8c47f90b6167f30b6557ee0b3e77e70b6557e20b6257dd0b6347d90b5e47d50b5447d10b4e47cd0b2e67c70b2e57c20b2f57bd0b2f47b90b2747b50b2037b20b1747ae0a2987a60afb57a10afb479d0a2987950af047910ae9478d0ae147890719a77f0a9177780acb47740a91676e0ab9476a0ab347660aac37630a9f475f0a98475b0a9247570a8a47530a8337500a5e674a0a5e57450a3b673f0a65373c0a5c47380a5347340a43572f0a44472b0a3c47270a2a572200abc7160a21471209f3670c09f3670609f3670009f456fb09f456f609f646f209ed46ee09e536eb081096e2095986da09ce46d609c046d2095976cb09b246c709a556c209a546be095a76b7095a76b0098f46ac095a66a6098046a20973469e095b5699095b5694095b568f095c368c093d5687094b4683093f467f093b467b09314677092a467306eaa669091a4665090a5660090b465c0903465808f1565306f0a64906eaa63f08e3463b08dc463708bd563208cb462e08c5462a08be362708b5462308ad362008a2461c0895561708954613088d361006ea9607087f4603009fb5f8009fb5ed085555e8086145e4085945e0085135dd084845d9084035d606eb95cd082f45c9082845c5082245c106eb95b8081245b4080745b0080245ac07fa35a907f045a507dc55a007e3359d07d9459907d3459507c6459107c2458d07b9458906eb858107ab457d07a34579079b357607914572078a456e0785356b07546565076e55600711755907684555076235520759454e0751354b07474547073a5542073a453e0730453a070c653406ec652e06ec652807143525070a45210703451d06fa451906f3451506ec351206b5650c06b5650606d3450206b554fd043aa4f3043aa4e906ae44e506a744e1068464db05bf84d3068454ce068554c9056294c0057c94b7066a54b205f284aa066844a6065054a10650449d06504499063654940636548f056c848703a3a47d03a3a473061d446f03a3a465061234620548845a060334570548844f05ee444b05e844470548843f05da443b05d1443705ca443305c0442f05b3442b05b334280548742105a1441d05984419059144150549740e0582440a0549640405724400054a63fa054a63f4054b53ef054b53ea054c43e603a393dd047683d5047683cd047683c5052143c1051b43bd051433ba047683b204e063ac04fc43a804e053a304ed439f04e1439b0476739404d54390047773890477738204ba437e04b3437a04ad4376047763700478636a04964366047853610479535c04794358047543540412734d03a4834503a4833d03a48335044f33320446432e03a48326043543220428431e0427331b041e4317040e5312040f430e03a4730703ff430303a572fc03a572f503e742f103db42ed03a562e703c052e203c052dd03c142d903b842d503ac42d103a742cd039c42c9038952c4038942c0026492b7024292ae036f52a9036f42a5036242a102ab8299035542950260828d0260828502d3727e02d3727702d4727002d472690323426502d4725e030a5259030b425502d4624f02fc424b02d5624502d5623f02e3423b02d6423702d6323402cc423002c1422c029d6226029d5221029e521c029e4218029642140282520f0282520a02834206027b4202027241fe01fe71f701fe71f0024e51eb024e41e7024a41e3024141df023a41db01ff61d501ff61cf022041cb020061c5020051c0020c41bc020441b801fc41b4016081ac015c61a6015c61a00157419c0163819401e541900163818801b4618201b4617c01b4517701be4173015c716c015971650155715e01557157019a41530155714c01815147018241430155613d0163513801576132016b312f0163312c0156412801574124012e611e012d411a012e4116012e6110012f610a012c6104012c4100012b50fb012b50f6012c40f2012b40ee012c30eb012d30e8010e60e2010e50dd010c50d8010c30d5010d50d0010d40cc010e30c900f650c400fe40c000f630bd00eb40b900ea30b600e630b3000080ab000080a300cc509e00cc509900cc509400cc508f00cc508a00d6408600d0408200cb307f00cc107e00cc107d00c7307a00be407600b7307300af3070003e7069003e7062003b705b004f7054008840500006804800067041006a503c006b403800067031005d402d0055402900365024004540200037401c00364018002d401400253011001c400d0015300a000c400600063003000130000
def p1 : Nat := 0x3ed648d2248ff5b624d2440a999877666544003ef79cdef7abdf38c5c1605400a4e728c6307bdcee0cdcabaa9778776ff69636da4408777565444322100a977877765504003c0e070180bfdfafb7d005f6f97bbddeaf57ad6b38c5ed6b56940000e9ba4e8c20f7b80d5298ba9877000655443229998777655040032988765540001312186c36190b85c2a130984c20000083c1e0f06a1f43c0380700143a8750da1b43686d0da1941a8350bbb7a8898765540009887766522433210fb6adc689000eedccb000a9988049687763534332100a368ea368d0028c0028b00000a268aa2688a2287a1a86a1685a140000284a0e83a0a789e278a067f787065511422321098873336445432009be6e32e6d9b66c9b26c9b26c000000026b9aa6ab777a889876554005787665543321110fc01ad91a44999877655543322209ca30841ee700000358ca00098877056544377877655411322108800067651113432fedc99aba98770008337364454322100a9998770006445438877765224332100db56e34480008876654443221110ff5b636924408777655444322110a14000000000369eda6ce9ada54ca56809ca4e746107bdc09c9aba9080700644f3beb9e78e38df6035d34cb38876655541132210ff6dac8d24400000207df6db79d75c71b0007876555242322100841e0038000358c0ac219778706551142232cde6b3398cbe5c0196cae570594ca65327928777655343320010f8fc7e1eff7f9401e5f2fbbd9ecf6fb3cbeb778765544433211083060c07efdf3e7cf5e3c7600000eb9e78e00037db6d71c71d338776544332110000000a6aa689e79e61c79659644a546526bfafab5a83a07b0e1a78402104849e041800a03ec5ed6b02b3a4e4e739f194e510400f031cc6b000a9980007556504446679787654431210999866766500444079787664542322018000007da69e69c75c6db680064d9761ceadeb6aba939462e839ee7358b581400797870161512423a988765543330201ff5b1b6890008556765433222100ededecebeb0000000000e7eae7e8e9e8a82809800d9362d7c1eeed09c9baa9181611d9d7d7d8d7d6d5d5d4d4d4d3d2000000a99844476655430089876445444030219876655542232100f1fc7f1fc7f1fc6f17c5f0400f07c1f13c2f0bc395264478f1a2c58b1000086000008776555422322100e79df8df6db6d80035d34cef77a88987600544038877662524332100db5900691200cbba00097787065588b99a987655400098877654400311218888765543331210ff37646890009218638a28607df00001e75dce79bdeb5900317bd6d5e37db6d75d74cf3cb2031c70db002581a448866765443333321098777644544232108400f038000358c5a94a866766544332001088756534332110008c20f7b5cd000006252a98a989988000987987980980980986985985981981984983dccba99998765540baec6fbf0beeb6cb2b00002aa69a280009279269659238a271c71f85f81f35e79d75d700d6738bdef6ad694a4c0094620839cf7000c6b16a88676555433221008888765443222100007dac91a449eaf5001d4e7f4f9fcfe9747a3d0e873f9dcd8483838281810000000000807f7f7e7d88575655433221000000dccb111a8898d1b376cdbb356bd5a74e9d19c000dccbaaa8987776009462d83dee735ac5ad4000988770611512429d3664b972a4c990000008f1a3458a02242850e13f82fe03f7e01c3e3787364454302010d33cf2cb2c80030af09f19f08987776004540131feddcbba99978700c67d9ee79bdeb59c6017056d504cd3a4c0d9362d741cf734086214b528e9df6144059440f7bbc06f7ab5ad9c62f78766151142232110bba99987700016155686765443221000898777655400032288775654000232119023f8fa3e000008f63c8f23b8ec000000000239a9877756544423208c200781c00018d6296a9877666544003112988706045401312194610001af6b9a00316b82e0280a02002098260a8260280e0880e0780e0682a0a82e0a8260881e0700206816058120380e0390080047465543228887655400032211ffbbde705bd80000033ab9a99800700565449887776544322210fb6a0409a2409876654441312110feeb63692440a0007978706551147be0f735ab62d400012887706554432211105d6d93ae3408d268f45a1d0e8341a0d068341a0000033f9e9787765544432201fc1f83ef7dffbdedbdb7b6f6df7400000fb9f6fed800fb5f67ecfd8fb0003eb7d7fadf57eafd4fa5f4be9fd2e701bd6b38c62f6b56b587765552423222108676654433312100fb5b6d8d22008667665443222010fffd6b8d8408aad500000a9802a551a8ce270000000289500baa0797870655448a8988765504003287765440032211009b80001369acd6693399cce6530984c661308227662454332210ba999080700464546867665543312110038071a544d1a966787645433320a56930025294a528c20fffeb6489a20098877775650400317876544003112100dcbba0009887705698876655543221009686766454331210cececececece00c0cdc0cccbcbc0c8ca89806765444311219847456541312110fdbd258db4484aa97787765540009a98877600454013df56dc689000c71030c2fbaebadb2caebae582dcf72d8c6358b58060cf9b35dc803265c976f63bd8af5fa898766544433320df69636802005857665433222100ff5b24924602bba900800474565483dee739ac0016a500e97870655441312110a8987666544333209259238a28618617e07c079efbdf3c00003aefadb6e78e37df6000035d34cf2cb2c6fbf0ff37646890008987666544333200876445444403021198776665440031128776554333211000d258d2249240db5d74cf3c80000c6fbf0bc0badb6caebaeaa69a28a009e68373365544321100eef7cdef60d6738bdef6a4290a3e8fa3e8ea368da328ba2e8ba2a89a24000000000288a1e87a1a85a1685a1283a0e82a0a82dcc88b99a98887067cbb78a8987655048e39a59649238c0880821800e300e3e4e3c5e2e1e1dddde0dededfdec0017b5ab4a5272904217c1eb5b1cc6b16052528954aa5529944a24924920024f27934997a1a0042e170b85426110880c1e030682c160304ad6949ca31800007b5ae85787883848382797979008181808079977876554443201005c00b5295a027294630ffeee0dccb777a998876554431121110d5b36c5ef6a8014002729461083dce6b5a04b12bd4d4d3d2d1d1000000cfd0cfcececdcca5694a5294a52930029200290a46900028fa368da3a8d0028ca1e87a2e87a228aa2289a22870028699baa908070064459fa7c9f67c9ee7b9ee7a00000000009e6789e277ffeb64818448c90000c8000000c6c7c6c4c5c4c4c2c3fb6a040d224000bab9b9b8b7b7b7b6b5b5b4b4b4b2b3cbaaa98877776005aa67978764543320a0a1a0a0a0a0009f9e9e9d9999999c9a8987655400032211997876222544332087665443333321109998776665440032feeddc99baa97870035b2268920001ab4e9cfa33e7cd76ee5bb77263a988876655543002aa98776665004032988777363544320093224478d1a2c5871218000000419873336445431210e78df7db6db6000d72cb4cf39787666522343201a000000279a69649248e289b6db85f7e07de75d71c71b019ce2f6b5ab4a000074dd2746107bdc06358a5a9418070064454322111d4ea34fa6d280349a3d1e8b43a1d0e81a6d3cc0000cbcacac9c5c5c5c7c8c7c6c6c500c4c3c3b9c0b9b9c2c1c1c0c0b9bfbebebdbdbabcbabbbabab900b7b8b7b6b277a99887655400037787665443222100006b64691240008a9b9b9d9c9c9b9a99999898989796b2b00002aa69a280009e49269985756554332210e6f7bd8359ce2f7bd2d48776554413121110bb9a997870004645dfbb66cdbb366bd7a8069cf9f3e88857565541132210bb740000002ddcb76acd9b362bd7ad5ab55a9529d3a5468d0a142800cbba999877000655bba99888756540009778765440032211db6d80d35d33cb2cb1c30befbadb2caabaaaa400280000278873336554432001f777be6f7b06af7ce317ad2939ce5084600781c000dccabaa8987775a988575655543210c58b0ddbb76f60bd7ef5db772d80c86e6ec7c6c6c5c56e6ec4c3c3c2000000c1bfbfc0bf00beb9b9bdb9bcbbbbbabab90000b8b7b7b6acacacb5b3b3b4b33d2df2adc6888876664543332001a29fa19fa09f9f9f9f009e9b9b9d9c9ca988777600544031efedd9c9aba9877026fbac6d2448337873644543020183c00700006b18b084289787061151433221d7ab500d1a7466cf9b364cb931e38766151143322110b3640580002bd5ab5aa80a552953a5428d09f3e780013a6cd992e5cb6867664540031121ccaba91998007005f3bdf7eb9e78e37db6035cb2c6717adab4a52539440003e0f738006358759cea88776454003221109867615114223210bbaa9778777655045587766543322100aaaaaa98876550409dab5a527200230801eeedd00cbba999181793498012b0049e4f2a944a2532893c9a4b24a2d140144a25128742a14ea753aa0d02813f8c630739ee7340c0296a0988770161512423feddd9c9baa98007b7b7bdbcbc00bbbbbbb9bab9b8b8b8b7cbba999800700655f6f6f7f9f7f8f7f6f5f5f4f3f300f20000eff1eff0ef00edeeedececebeaeae9eddbb00ea03a73e603970e1c7800ddbf76ad5b75ebd9af500000006900033e6cc032e4c98f180c572e61c182e5fbd7aeddb802d5bb566c5898776665443320019f3e7809d366cc972e5b694da4b603a4e8ba1083dee0354abaa9877000655443e79e38e37d80d72cb3d33cb177877633454321109e79e69659238e38a184000081f7db6de71c75c6c001a659a666988776454003eefeddcbba999800e06b498934409876004540322110a9984447556544309259a592300088002171c81cffbddef000deb59c6317ad694a42709463003c0e000dccb777a99887dedcc9b9a9998760a6718a5ed6ad693948110020e73dc0034e762d67898776533432110088765540003112108773364454331210e7cf9f2000388001c376edfbb6ecd9af5eb0000000d5a74e8cf9f3e6ad40005273946317c1eeee0dccabaa9887778a89875565554300aba987700065511499a9876554333020f3bef8eb8e78dc0036000000035d34cf2cb2c70c2fbefb6ecb7778a8987760059248238a286181f75d79d70006c0000357be718bdab5222877665334332098733365544302018766555554322100979b97979a9898999897021c020005051810001041868018041861800401861a0020820060804104bb0ccb00cb0000cc0000939292009190908f8f0000888e88baa69778765440038383848382820000817e7e807f7f7e51b00ac002aa699289249e69a59640238a25e15d77e07de797e779bde759c631705a73aba9877666544002cb931e3c58b061c164059b376fddc382e5ebf7800009742040802e5cbe3aedebb72ddbb602d00b200058af5eb55ab56a53a74a95201468500a00797870565441911a3c68d1400158b21c486b2140a56809ca4e73e2f83dc09c9baa9877000655baec70c2fbeeb6c02aaea58f4236006808cdad8bdec220800001482181e7de79d71cffeb64691248ffac93ae344000c99c9002a2aba28007005651124232aa9a289e796696428a28008000b4002220323430a1330100313330110430c104108208028a8ca8628097dc70071c75e74108174214514581f21e20c00c202041008c1c1c41121c884fb18e7798de73ace00905ed6052b49cc0094630777cecdc7808c8b9aba9801113771121004249a492455200228a069c8a182086081f79d75b71b6800001906000b5ed5a5283294a5b084000aa2052736c66dbb236c0080118400d7b5cd0314aba97787705113221a4921c84b251ce2f6a56934a5328c4111282766253343210fc36f4963401ba9988888676050034c24104165191c651249248e7e6e6e6e6e6e6000000000000000000000000cce5cce5cce5e5e5e4e5cce5e5ce739ce739c8318c6300c02c006318c6318c6000b8001058360d816b5ad6084210d816b5ad6b5ac1b58210842108436002b4a99686766454003287766454003221100040c0002249fbffbfffdb6db591a4409877666544332110ffdd636d0040fb5b1b492440dfc37efddb76ecd9b35ead5a7480d0033800003365cb931e3c78b0e1c78f1dfc57c05fc187002c17efdf960254a93224488f1a3458b162429a98776666050343826884848383827f817f807f7e7d7d000000000f7f3df9f5e7cf7f1dfb76945ef83dcd6800002d8b9000686760151413d1a33e7cd9720001771ddc38b0dd79787650040311218847465541312110f7800ef39bd8000beaf8a986765552423201e00001d1bcb18a8992686765443332108772622533432010ff5b248d22008776665004032211ffbce58d12008667654433332110d64003489000b6db6c6d2200
end PackedRepeatAxisBook1
namespace PackedSmallAxisBook1
def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)
def atIndex (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let gain := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let loss := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      gain-loss
  else 0
def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (atIndex n block ob rb pb sb tb header data)
end PackedSmallAxisBook1
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
def forest1 : Nat → Bounds := fun i => Bounds.large ⟨((SparseAxisBook1.flagIndex 7420 0 1 1 0 0x9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf932c99726594bc9964cb932ca5f265932e4cb297932ca5c99652fc9964cb932ca5e4cb29726594be4cb265c99652f26594b932ca5fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297fc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f932c99726594bc9964cb932ca5f265932e4cb297932ca5c99652fc9964cb932ca5e4cb29726594be4cb265c99652f26594b932ca5fc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652ffe52ca5ca594f29652e52ca7ca594b94b29e52ca5ca594fc99652e4cb297932ca5c99652f932ca5c99652f26594b932ca5f932ca5c99652f26594b932ca5f26594b932ca5e4cb29729652fe53)) i,((SparseAxisBook1.atIndex 7420 0 1 2 0 12 12 0x9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf932c99726594bc9964cb932ca5f265932e4cb297932ca5c99652fc9964cb932ca5e4cb29726594be4cb265c99652f26594b932ca5fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f265932e4cb297932c99726594be4cb265c99652f26594b932ca5f932c99726594bc99652e4cb297c9964cb932ca5e4cb29726594bfc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297fc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652fe4cb265c99652f265932e4cb297c9964cb932ca5e4cb29726594bf265932e4cb297932ca5c99652f932c99726594bc99652e4cb297f932c99726594bc9964cb932ca5f265932e4cb297932ca5c99652fc9964cb932ca5e4cb29726594be4cb265c99652f26594b932ca5fc9964cb932ca5e4cb265c99652f932c99726594bc99652e4cb297e4cb265c99652f26594b932ca5f265932e4cb297932ca5c99652ffe52ca5ca594f29652e52ca7ca594b94b29e52ca5ca594fc99652e4cb297932ca5c99652f932ca5c99652f26594b932ca5f932ca5c99652f26594b932ca5f26594b932ca5e4cb29729652fe53 0xe60e40e21e00de0dc1da0d80d60d40d21d01ce1cc0ca0c81c60c41c21bffbe1bc1ba1b81b61b41b20b01ae1abfaa1a81a62a41a20a019e19c29a29809609419229018e18c28a18828628418228017e27c07a07807617417227006e16c16a26826616426206015e25c15a15815625425215024e14c24a24804614404214023e13c23a13813623413223022e32c12a12822612422212011e21c21a31811621431201000e10c00a0081061042022000 0x200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a835200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a83526a600000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a835200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000200000000400c00000000200000000400000000000000400a01803400000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206800000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000200000000400c00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a0180320680d21a83526a6d4e00000000000000400000000000000400a00000000000000400000000000200801400000000000000400000000000000400a00000000000000400000000000200801402c00000000000000400000000000000400a00000000000000400000000000200801400000000000000400000000000000400a00000000000000400000000000200801402c05a00000000200000000400000000000000400a00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000000000400a00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803206600000000200000000400000000000000400a00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000200000000400000000000000400a01803200000000200000000400000000000000400a00000000200000000400000000000000400a01800000000200000000400000000000000400a00000000000000400000000000000400a0160300640cc000000000002)) i,((PackedSmallAxisBook1.atIndex 7422 128 9 1 2 0 0 0xd80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80b00680480480200 0xffffffffe00000000000000000000000ffffffffffffffffffffffc000000000fffffffffffffffffffffffffffffe00)) i,((fun j : Nat => entry 34 0x908b194de26942ed288e770c6e22228d4080e4fac960218b5498a03d92b6068a56db8201632da050f210092064f2924522d0ee91a781b264994728090e9e6c4a2518f8f770e00ecddc205055b7883b7549e6807ee4794152425e7fbb4c078e284cb9c676a6ed713edc4498662f70060db22d25a66ccef668dd98d01a4f1991b687ecb59584e7c124607c555b964dde92d5077696016362b3525879df5dd44d4113650d636d6d24ca394048d3c0d9121d3cd8940d14adb6e25d9d0a40727d648e1c01d9b306d9169000000000 ((PackedSmallAxisBook1.atIndex 7422 32 15 3 6 0 0 0xd6de00d6da00f6ce00f6c200d6be00eeb400f6a8061ea2062e9806ae8e06a686042e7c01b67000f66400f65800ee4e00ee4402763800e63000de2a00e62200e61a00ee1000ee06061602016df800edee00d5ea00d5e600d5e200d5de00d5da00ddd400edca0265c20195be01a5b60265ae00dda800dda205ed9804ed8e04e586056d7c066d7206ad6804e56003e55803e55001754404253c01e534016d2a00e52200c52200d51e00d51a01951600dd1000dd0a04c50a026502025cfc01d4f800dcf201c4f200ece8041ce2041cdc042cd204acc8041cc20414be03dcb803d4b40414b00264a80264a000e49800ec8e05ec8405ec7a06ac7005dc6a05e462061c5c062c5206ac4806ac3e062c34061c2e062c2408641c05ec12049c0c045c060423fe0403fe02dbf800f3ec04abe201ebd800ebce00ebc401e3bc00dbb600e3ae00eba400eb9a00eb90062b86042b7c04237400eb6a00e36201e35a00eb5006134c05eb4200f33600db3000eb26015b2000eb1604230e035b0800eafe05cafc05eaf205eae806aade062ad4016aca00dac400e2bc01d2b800eaae0412aa0412a600ea9c049a9604ea8c05da8604a27e049a7803227000f26405ea5a05e252046a4806a24006923c06a234046a2a06aa2006921c06aa12066a080769fe00f1f20169e80171dc0429d200e9c800e9be05d1ba00f1ae00e9a400e99a00e99006918c06e98206e97800e96e00e96403295a00e95005d94a04a14200e93806913405d92e05e12606a11e06691408210c00f10000f0f400f0e800e8de00e8d400f0c805e8be00e0b600f0aa0260a200f09605a88c06688200f07600e86c00e86201685800e84e00e84405d83e00e83400e82a00e82000e81600e00e00d80800d0040088020080020080020080020080020048000040000040000040000040000040000040000040000040000040000040000040000040000040000 0x200000000002aa000fce0970805d75d55d55555555555405555579175555555d55669249a46646646595400000000000000030000000c30c30c3c0c000c3ff00c0000006318c63188421084210aa2ad6b5a8857ad6f965555555555565765965791765965508001555555755589749000000043ffc0000000000000000000000007110842108418de31b2318bdef894a3294a00000210842108420084010000294a5550000000022222fbfbfff211d111baa65d8ccd32a5310a421080000000008420000010a48a28a28a28a2a54d300000028a28a28a29251228a28a28a54d34d34d34d3430c302859685041085d75d7508e8a23a28a104104104100c30c30c30c30c30c30c91860c300000000000210862108421084216c5a9bdeed4a6f7b80c6318000000000021084200180800000084216b5a1638e38e29a92495f7df20920820820a28a28a28a28a28000066696fdd8866633333333333333000000000001b61a490491249248000dddddddddddddddddddddddddddddddddddddddddddddddddddddd333433000000018c60018c62100018c6318c6000000040c6318842108400015ad6b5ad6b5ad6b5bd6b7bdeb7aa0000000000aa809d6739ce6b9ae6b5d6b5ad6739d6735ad6b580007884210a8f7b5b9d6ab5688420000318c6318c63ffc000000fc03ff3fffff0ffffffff00ffc3f000000000000ffff0030000300000ffcffc0003ffff6db000000000798000000000000000000000000842108421084210840c6318c600000000000000000000aaa000000000ffc0000003f00d50000000033333333000000dddddddddddaaaaaaaaaaaaaaaaa00aaa00000000009248924a492492400492492000492492492492492492400065eecbdef6bda318c631294a5894a5294a0882212908922484494a52e129420a4200000100089084400000000022522289855559555555551084310c421001084294a5214a529439091318928c4210016c5b210831089ce70739ce7042318c60342066b60c000a52bdad841ac614a528c43014a5788ccc7885544400000026444444444488833333333333334113111411000444111111110088833333333331111111112cb2c41040410410410410411041041040820000000008d7ccddd181111800eee0383830000000009994444222240050000a99a9998884445a940020000000052d4e5295039ce73988442088a4444222200333333330030033333330ffffffffc000000000000000000fffff000000003ffffffd92492491b6db6c00000000000006db000000000024920000aaaaa0000000000000000a660000000000000000003000000000000080002aaaaaaaaaaadb6d2492492492448000002421084210842108421084200008421084210841f06920004924036db6c0000a28a0002dadb6db6db6eda80a92000a518c600000000000008421080000000014bddeca5294000000000000000000000000000000004924974924974924904024922aa8002aaa000000249249d24924c76d880490c040d557ff5555554f800002aa8002a800777777777777777776aaaa000000c0077777776c6c660c333333777333c3333399d999666664444444440000040000002108421084210842108421082108421000000294000000000000000000000000000000035ad8c63174a539cecdb0009000000000c6b6108420318c63a39c00000000000001a000000000421084210842b6db6d0001ff0001c003fe000077818111811111801010818188871100000000490000000000000000000210800000000000018cb6ad76b59318a108780064980aad4f500002108210880210833108425ad6c608217d28f9ce6e6b9ce74a929c8120000013c427ce621404210843190620000000000108429245248924924924a451250000000114a22800000000036315ad716c635ad6d6d8d67767773ee0555626aaa488776b678c694084e0000000000000000294a50842008020b6db6da28a05b40a00000b6824924938920024920127124e22222222215555555587722222000000b6db6db6db5145224804049220c20410410410400000000008000200200000000055c724a51a939cc66d5084a129425284a5a000000001acbad6b8ad6b5e2f75ad6b5c6d18c6318e3094a4c02108852884211aa54a525284210840000400000000000051ef84a527ca4d94b35ad2b4a3def6b5b2e559555dff555eee77e22222225660008db002010400007b40000000422000002000000000000022202a2820ad6b5ad6b5ad6b5a82b5ad6f5adef7bdeb5ad6b5ad6bce7380bdef7bdef7bdef7bdef7bdef7bdef7bdef9ce739ce739ce739ce739ce35aeeb5ad02b70084200884210042108318dae74e63009c27c5e2a000000000000000010000000000000000000000000000808000888888888888888888aabdef5ab5a000003000000000000c6321083318c4430c8866666666666444444444440ddd9000040600ccc999995550cccccccbbb7be0d6b5ad4884210842056b5ad6b5ad6b5ad6b52a2aa0aaaaaaaaaa18c631842308c0005821000000002008421080035d75d75d75e85e35d78208269976596596595140000000000000000db000604006da49242108431084210842108404210835ad6b5ad6b4c69249249249249224924924901084210810842108420f83e10842108420d6b5ad0022225557ff22522222222222552222b6db5b6db6db6db6db6db6d8529ad6a109528421084205294a5294a5294a5294000f1c7c0000000001004210042178401084210800000014a502108421084216b5ad6b12962521000a5294651084210840000401080000002135ad6518ca000010acf7a1f74216878880000000000000000380e0d4e73bcf5a9ce77bde77bded6980000000000000492000000030806db6da4924066666666666664444444444440c8866aaaaaaaaaea8042a10844210842108421042042108421083e0f84210f00000ff03003b00000fc000000000036b5ad6b4a928842108421084210842108107c1f024120900024803026db75b6d2908c2b0ac2b18563180c25294a5294a4a529484000040049000a0102da48008555100000000000000003333d3353335b6eb6dbaddb6db6db56000006664446444404000004994449499000434d34d2820820820820820238e3768a28a996596595d75d7294a5294a52942000c6300c6318c1118c6328ca55500111111111111111111111118888139ce739ce739ce7318c0018e600000003ab5ad6b22222220000000e00222200002220000200000280000000002220222e000000000000000000000004ad60977b5bd6ab4ad2b5cef75ad6b5ad6b5ad72a50421084210842100421004210842104010000100102800902280080000000000000410a6945d6b4a3e8c6316b5bdad7020010000084210842f085e1088222102108004000e63a16b5c56b62d6639d0733186631684210b9659a4924925add76076082086176595a68e00008308a54a04e739cc139ceb5aceb5ad6b3056f7bdef7d5f5569a5d75d75d75d78975da0155555555555d55d75d75575d76318c632ec6318c62e0b5800000000401004290aab5ad1008019060318c4200c6335ad3188410840ad6b5ad6b5ad5ef7c2524a60f85609482b7adef77ff7fffff5dfd8305d75d75d965991965450000c18618618618618618600000318c062104200210835ad6c1ad94a4d6b5294a94210840842108420cab2ac656b5cd694a529465e94bdef4be739cd294a529ba6e9bded80bdef7bdef92a8a02aaaaaaaaaa92d6108421084210a2732b8a5084210866f7800a739ce001c52b1ad695ad635a649a734ce65295a0c0000180c4200c6318c0318c8318c6294842018b5c1294988439085108821084210840842108421039ce739d2920c6394a4630c642108421089480006b5ad6a90a5a94a502b5ae694a6739a5295ad6b926800004924924924000003fccc6556555a555556660056555006a6aa5299ce694a56b5a5294a5294a3de0ce739ce73922a202002aa0202a6db76d76db6db6d00002daeb3355505005550500888f333338838888512122212222210002333111d133bbbf84213739ce73dcf0020f780000126c9a8e79ba0e77796666888bbbbe1e454ee88666d0d5aa39e7a279e79da70000000008308071571870091e926aaa9228619a69007a27a69249218a192491e85e79e89e7a69a69008e8a248e3a248e38e3a28a285555555d75d75d55400c04084011048102f7bdefcaf29ce00004210c5294300080024c6498c69252d4981caf1ed6b6ae741cd51451451451451450d0145145d86145d8617614a175d75d788e23182f2bc1b0842f084218c61987294e56200003834443ccc773cbbb777a6a555300000000000300200014410410208208208002734d41c40d40d7777eeeeee999997ccc3333300000cac49234e3513521860175d7529514b28a145147975e75d75ea94a1020421084210842100004210842108210800ad6b4739cf001c004e528c5cf7b9f101e07810849638e48da86285d76079e7de75a693000003002702016616ad419ad6f7bd717c671505f39b5ed6cdf39cdaf7be737bdf18c581c2106918cc215c4293e58ce259bdef78032d6ea5a6d273949ba9ea7ab4e749e9a00000018840210821025b9494a51926294a094a4b39cfc7bdad3ee9be6ded6bdad38294a5b5aa52b4004249a4924576926bae98e5c5ed6bdad5a00001804c1018001000324ca1084f7bdef101831b1291cdad6b4706b5ad7b9cd6b46060c64210601004004e525acc7314a50418c735ac8b5ad6b1f0835af6b5cd6b00000c02108041090203002220444b40003082204a47409885bf6b680c089080201c71cb2cc3202aa080010000e0000000ffffffc0) j))) i,((fun j : Nat => entry 36 0xc5c397870db0de8190f8dc58e4125e11f6c147f1a0551461d1f3a13d98ff0012f5798ce1405fd9421060c05af0f60719b4126d37894116ce8c9810a4e15cc106c9a09d0ef89a26b0eb47924e104d3f2fc10916031a0f6c4b4a10fa4929d10e6bfc8a60e54492cb10091e2df0f3cbb288102cd4a0b10d5813370f80dc2a51119a23540b5f369c60d6badcaa0a7f526bc143c08b8913f7e7b6c14c44abc315086bbe0148029ba613b3c6b4f136fa5b32110a7ca2c0ff9f89b80fb5d799b0f71b697e10c65ba0f10823a9f2103e199d512a342adb132b84b1512e763af8125f21abe121b00aa011d6dfa831192bea6611e714efc11a2f3edf115ed2ec2111ab1ea510d690e8810926fe6b114e9da49104e4ee4e100a2de310fc60ce140f81ebdf70f3dcadda0ef9a9dbc0eb588d9f115dc337111e6053ab11a1e438e122a263c80fc4fd2c2126e473e51039be04a0ff59d02d118e630db114a420be1106210a112b26840210c200084107ddf0670fb17c0100e613290a0dd8f08cf0d94cf8b20f2d959610ee9749440ea5539270f6d5aff30f2939fd60e1d118ec0d50ae8950cc86c85b0c844b83e0c402a8210ee518fb90ea0f7f9b0e5cd6f7e0e18b5f610dd494f440d0c8d878125ac61321216a511511d2840f8108e144e01049f34c31005d24a60fc1b14890f7d9046b0e7167d820eb12d4140f396f44e0ef54e4310e6d0c3f70e28eb3da0de4ca3bd0da0a93a00bfc0980412791138111bce37a31178c278611610f1ab10bc94ba71100b5bc5100066fc9119d88a0310ccca0201110eb03d15179150814d3704eb155bb2525148f4f4ce11550c05a1105115500fcc7b42511c8bd291130d2cea91284eae6f120cde2ae1088a900311b109cb511849c27310c86e6951054e6ac110b0bb0ba10844d6780e6022db80f885a40810f937a6210d1259ab1115469c8108d0498e1159679e6105918dea1014f7dcd12f68941f109d39e07137ecb459133aaa43c10694e26310252d2461048e39711004c29540f8cb5d930fd0d6db00f4894d760f0473d590f9ceb20c0fe10c2290d0831eed0c7fefeb30bb7e87e70b73c77ca0aeb857900b2fa67ad0d9073f270cc410ed00c3bcee960d5c883830d4c52f0a107873b8a0f7824f8f0fbc45fac0f5497ec60e205d7260f00183ce0f20ac3220e77d63930ebbf73b10d53fa6cf0e042515d0dc0041400e8c671970e484617a0c6b5f0af0b535ced80bf7ade790d3043fa40a6f1d2430a5ee7dca0ffd447f20f58ca1ef0f14a91d20ed0881b50d200eb2b0de8161f70c53abad40952bf6e118060c1991c7c07f0e1d8c8bf821d0449f481e9d0fff71f25520311e14cdfbd20be180df2035d60a51fad9406b1e25034351d58a03de1bf3c5ed4199ed224719e2f326419169020d1af3772d91a6b3529e1c03fb34d1c8c3d3871b7bb9313188e4e1d3177dca15f176d94ce617f5d6d2017b1b5d03187e18d5a1839f7d3d19065ad9419d2bddeb194a7bdb11ae341e601b6b83e9a1a5affe2618c239d77172973cc9165d10c7216e552cac16a131c8f1618efc5414905f01f144c3e0021518a1059155cc2076166d460ea16f58812515e5040b014d48003c14081cfe515d4cec371590adc1a154c8cbfd13c3fbfc8137fdafab133bb9f8e12f798f7112b377f53126f56f36122b35f1911165651a115a7753710d2354fd15e3f455f166c3659916281557c16f4785d31738995f016b0575b617c0db62a18491d664188d3e6821804fc647177cba60d159fd35421901ff4091879bd3cf1614942c91c4b681a417f17b39517693935b17251833e169cd630316e0f73211658b52e615d0732ac158c5228f15483127215041025514bfef238147bce21b1437ad1fe13f38c1e113af6b1c4109e499590e2d46d650de925d481624c974213375e6021447e26771403c165a13bfa063d15e0a8725159c877081558666eb1514456ce14d0246b1148c03694137b7f61f12f33d5e50da504d2b1a260473019e1e37131c8b2d8361d136f8701aae4676a1b36887a41af2677871c470c8181bbeca7de1b7aa97c11a6a2574d1969d6b521ccf4e8531c02eb7fb18ed6e60518a94d5e818652c5cb1c4a586521700520c116bc310a418991816f1854f71521810d613517ccb51181788940fb1744730de19657b1c619a99c1e319215a1a918dd3918c18210b5ae17dcea5911798c95741754a85571915806bc199dc26f61959a16d918d15f69f178cefa8617108753a16cc6651d1688454ff167091f241678100871633ef06a1600034c51644244e215bbe24a815abad02f15efce04d15678c01214673d4171577c148b14ef7f4511533a046e14ab5e43414070d49313c2ec476144b2e4b0136b4a1a7138f008d2149f849461272a2d7014231c3fa168ca0e8b15f4299d814f3daddc13defb3dd139f35d4b128eb1cd710ad6f28013272918a12e30816d129ee714f0cd4463490c902532c0d60e3d0e0d1cc2cf10cd8a1cd40d18673660c9480cb70c505fc9a12af1c5c8126afb5ab1226da58e11e2b9571119e985540e7d418700c4c0430f1623b9bf1159b77bb711cd18c1c13514dec61250ff2cb173789a9f1a352a05716abfbc2b1667dac0e11a98bb53137dbb9081345743d81194d16ec131188834121139c3911a506b651160e5b4817343dc6517785ec8217bc7fc9f1760ab6a716f01cc481800a0cbc151f0f66a13b2b6ffe1496cd6301452ac6131386495bc140e8b5f613ca6a5d913422859f111cc4b2b1389953f612c90be8c1301533bb12615dda613618333f12bd3239e12394bcef137614143136a3a65513ba351601331f312612edd210912d94130511d8f27091188f7bff1144d6be21201047c011e9511e51155356bd10d8a3b0e121d1372611e927b8212613474312555ac56112d23606127169bbc1265900cf12a9b10ec133dccc141381edc3112f9abbf612b58abd9122d48b9f13fe5617d13c60ec4e12fe0758212b9e65651275c5547141db0f1d1787845aa13956eee3138217293131d623221355a98511295202e81289467fa12b1588b11255842b8132dc0dfd13cdb641312a5557611281c869813a5a435c132d9779b1321bdcad12edfb76b12997bc7312056014b109482af112f22da9412ae0ca771269eba5a11dd4e09512216f0b21225caa3d11ed8350d11a9624f0148af3b4213be90aeb1402b1b08137a6face13364eab1151335b7c14cf14b5f13cec5f64149b28fbb145707f9e1446d2b2515236aff515df98bd41412e6f81155756b9a14df49fd8134683f2a130262f0d12be41ef01372f196c127e7c85e1235ffeb611992d07711e1a9a20127a20ed3138aa4f471179d22d7139ada3c01356b93a312463532e11bdf32f41135b12ba13129838612ce77369128a5634b12021431110b1cac0b123eb71cc117e2dc621072055790ed4e3b400f0d2b06f0efcf5bf60b7fa12b70c07e32f20c0c3ec7d0bc3c22d50bc81dc600b83fcc430ce47b7c20b3fdbc260b3b8029a1121204b61138fd0f4110c8f6b21209bbad611d1745a71165414d30ff8e8e671150b06cf0fc81fa9a0fb06c4be1038ae4f8105061ad4100c40ab711f1dee9911adbde7b1231a452a11699ce5e11257be4111d5cff321185d542710e15ae240f83fea7d10651bf3a10dcff4991098de47c1054bd45f10109c4420ee864df20d37c21060bebd438b0af75f27d0ab33e2600bdb9ef120a530e2dd10f19029d0fd53273b0d849a43a0bd3f774d0b4bb57130afbbac080ab799beb0a7378bce09e6db2090eb01d8c30d5fd41bd104487fe60f44393eb0f385f8fd0e3810d020dafcecc70df84b6700d3c1da910caf800cc0d77877980c7738b9d0c2b99a1d0c5f855c10b6b104b30ce7c75fb0b2b4ae220aa308de70ba3579e30adb5031709a2ba1ec0a1f227380a2f57bb10996e06fe09f7106820ac3736d909eb36b9409b2ef66509a715b770962f4b5a095e991cf0a6ac18b8096a72cbd091ed3b3d0a2afc226096ece64808dab2b20089691b03092aad62b187d0920914eb4d12814ea13f751536ec2a81a128347d198a4144317796e7d31668ea75f16f12c7991d9bb18aa1e23f38e41eac3591e1a75ff23b1afe4127519edbd2011844c1cd91a295056a1888e2cf615aa9d4de1486981b714427719a130a0a6d2208a2c53b1fbdc94e42256de18e21ce9c15321465a1191ef16648d1bab4952c1ddfd28c71d579088d1bef6a5491b23074f21a9ac54b71801b080e1912348821889f2848199a768bc1f34779581fbcb99921e68149011c97073231c0ec52e91b86832af1b0e766ee1a42136961a86346b319fdf26791975b063f19b9d165c19318f62217914b411186987f56146ff472d195545d4e19dd87d88199966d6b18cd03d13191124d311b4a09a5719290196e19204a65813b5d97d51399ca86e1349cfd641315e41bf162f936de1673b46fb15eb726c115a7516a415971c22b15633068714daee64d14cab91d41552fb20e150eda1f11259b65e10a3b3169f08e68c60e08a26b5f12222f25e922ef5564123779767b21568f5921ffd8eb76242f698ce21ca407c81e64c8ac720c9f1bcd1f312bb1e1d1023a362159db3cc1e98b466b1e38846e81cffee5bd1e107263120fddd77120317a71a1f65176c31dd82b1021c77ac5831ef8e45ef1d9865a701d88305f72363068772296a381f1aaafa9301aef1b94d1bff9f9c21c87e19fc1b775d9871a22b88f621115ea242199a0a5e24cb2cbbb261fd1c4c24870bb9e234e75a73223df19fe2221e2a9821f9d09e122c633a3921718e9a720891c9ea2000da9af1f78989751f94a78dc21b5af9c420a52b950201ce99161f0c658a21f50868bf1fd8c88f9212d6d98a20e94c96d20610a9331ec8448851ef05693b1e84238671dfbe182d1a8a9003f1a2e923e419eeccd521789a3c4c15689bb64233266b0c2442eab8022aa24ad222fa1f5dd23baa8b46222dbc5861bba6ee531b764de361da32fa0c1d1aed9d21e6f92a6321615952e200cb449d1f84724632094f64d71f44acdd11ae23230e1a21a8da51b322ce191aee0bdfc1ab5c48cd1aa9eaddf1a65c9dc21a71a38af1a2d8289219e9618751e73ee3ef1debac3b51d636a37a1efc304291db7c08101d739f7f31e400284a1cdb283401c631b77f1ceb5d7b91cefb91441b8adec3a1b529770b1bdad97451aca556d11a4aca9ad138bb4a9820e0becb91de750a2919611f83b191cfe81e18d8dd8011894bc7e418509b7c7180c7a7aa17c85978d17843877017401775316fbf673616b7d57191af9e58ea1c0a6995e1b82279241c86d1eaa1bfe8fe701d0f13ee51c92ab99819d609c2519a54085816a02213d16637f283161f5e26616a7a02a018d481e76184c3fe3c19a0e4ecd195cc3eb01a2926f071aa58f4541a616e4371b61bd0321b7dcbf991b39aaf7c1af589f5e1ab168f411a6d47f2419e505eea1918a2e9315db3d2491ab91070618081ee1f1b7999c701940b4f4a1774032f71bc99477b1a4103b4517fc45331189060e5918848736b18406634e172fe22da16ebc12bd17b82431416f79adaa17c3fde02177fdcde5173bbbdc816b379d8d166f58d70162b37d5315e716d3615a2f5d19155ed4cfc13f27c68f16770053514a5f2f5714326b384175398a05175f724f31657a5795144e50c88140a2fc6b150300704149271ca5151ab3cdf14d692cc214b305bf913dac90b417d77f0b41411d743014220c8a8142de6396148e3f97c1455f844d15fa97fe914b6283d015225b4a4149a1946a13a9ffce711f2ee9ea1dcf9d44e1ef7d4a9e1c060dfd324fbcc925219654c2423c68263425536ebf525dbb0c2f2492e568b1d5ab30641d9755f1f1ae9b047118c8a8388154e9f883229aff1ab25c82f97c2262b7c7b27b897cfa2663f2c69290d3cd8c277476cdd27fcb8d1726ec34ca31e1f97f591cd27102a1c4a2eff01de2f509e1d92fa5931d0ab85591bc1ecfb61b71f24ab1bfa344e51bb6134c81c3e555021b2dd148e1dff2d667190cc93a51cda187ef1c12111231b5d616a71b5187bb918a83da9717f06b843192c2414617e7b452d16930f49c15828b4271542c5d961747bef18165f238f71516819b614aa4e8e3149e74df514823c82c29ca7a4bb27b9a784c29c61eb3028f9bbad923fb7dd2a282d58a822d63ddd612760f5a2b2694929d3232f1acd2226e91769310d76a7f2e47f43932ee81300b26845d55b2a9281b8725d40946a266c8091d1fc9a2fd12aea23e572a1dc0e002c82e9f062d4f4cf5d2bb686eae2884fad522e1baffb42895301ca279085c4426684e5f42ecc040a5252b5cb3e245ef9ae723caddfbf239296a9026c422bed25f7bfb95239b4dda6220a05e5a2131c9315240647cc62339e4c6f20c8e207b226d81c1721a11ebc02118dcb86200858b1220909ab4c1f8016ad81fb85e0071f301bfcd2040a00411fa0aaa2c255f486e22737d3e23259f0dd7424d2aad1d232e0b1811ea7d9f931c9816e7520c4866f0214cc872a2158a221820d0601de203c446b61eaf580f52003fd1871f7bbb14d20481e1a4208c3f1c11fbfdc16a1e1b3c5ce1cc69753c1c8e5000d1ea37e6081ef3791121e6b370d81f379a1301e27160bb247e5488723b1f1830236dd081321d9660f02261a812a2151240b6225d4c79f22f1682c621d50a76522692628c21e0e425222e9ea16422e58e7d923fa6e1d8219cc323521896b5e52114811fb1f2bc06421c827651f1a117392c19950b3df1a1d4d41a19d92c3fd1d9ed40811fd4965d01fb40267c1d16920471cbabda4f1950ea3c21ce5f22dd1ca1d12bf1a4cdd6331884b09ce1b2975b031b1d9c0151dc6e61381d7e6978f197d57e041ac4ea1f41a1d76a7c189c63fa91853e760119807a5db1934db45c17a7eee9b165349e0a164314991159ec39f01576b193a147662d3e173be542a16c6fb04016373aea316477031c163b9682f162fbcd41146a892513071b37922653bd7f01fec49bab2435d7edf1f6baf3361eaf817581e7eb838b1c8a1dce41c29c46fe1b6dc01821a80c91d7194c8ea3718b41758418480db1317b3c898917935e097176fd0fce166b26a48165f4cf5a15b676fcc164eee47f28e876b0f21044bd8220ec987a71c7e1ab941b55e3544179c153ae1df353b792483bfd64238b1892d280436e7a23837116817903b8c01592e9f03344f380542c83f9a572b6230a1828d099ed1285ce8c9b299cfcf2829515dda924c6d122f2401ec33b24566be3322250526f20b4512771f1b8b1c91f0b55d5021104eed21e8eed8041d8e9ec081d728fca21fc78392f1cfaac7431f8f3c3ff152e34f923cd3583f73a4a78bc630c1ae29d418d751892f248c863388112dad39b97f87534bb41ac6339a885d9304545d502dfc552143a9ecf05b3b6b320b3321aaecb9313e167e92af2b1b0b2aa2b70002c8fd35452a1a74fc627c5813393c824dd9b36178e31c2e37bef1a2ce319e8930c09e74b2a6dbb90b32c24ba942c1b127bd324a3eed22b5ee4bdf2f2c34028355b6073e2e700644a274c64c27278c2a2b92547951072d8f125ef2d8ae02c634660514132f983472283c7e3a92c76008c72a04d467129f8fab8329dcebc1d2516f539d27f85d38c272bfa335265f972de25933428723162e5432335892e423bdcb31e266b70dcc22ad472a924e62bfd024a20afb32777c2b1723f1b6ec2207c09d4828c08e0bb29590556e28987c004264b064da27efa607625465bf531ecfec04a2385ad451217c589432027b38b2246e1f40e2462459212258f0e141ca30a4731eef46dea2010002d71ec2d93a81eb6ff8ba1c3a231d9420235f114178e43852d0274c292622f442326171a93625ded34062556913cc254ab78de24ce4f39224460d35832165332e28cc3e546317ccc32a2bf1f0bb527afe09e4358af09573281768b033f22a8a8318127cb530885721c2d56cb0bf2ba1f60aa2a695ff8026e37d98d44ffd64c94533c206d38bd8c60534cfd28ca5562b611b47fc66f303abe29dfc3a8a3e25836643cfed34036f8723ddf80ae040e8fab863b627ad9c4399ec46e3d6f1b6e33a5542b6238b0a2fc637bc2deb8338a5316038785ba96363b44a473496a4eab347a6c8e233b9e337932211d2ca2f9fe525e2edf5bcf52eab701512d8ab6c632b79e3ff42aa9256112a9d4bb242998a159d29548058028f8abf8828881d52927f401a0127bbba4d227540c3ec26ef5747a23ea38d5f4d73c13f246dcbd5953b22b570a3e38329013b75fc04f399914f8364f29b0a34452ce2123f07b812f41a5287643b86314c83f842067c35231920e617cedf2952823461b425230a1b513dc4a023ea897cfd3d0fd1c4f4fcbd78574e1b5e1cd4928f9f0b44630368b42d6170ca3a1e0b1844c76be6314ad99cbf7479c36fad45a31791844d6b48c14405f5edf42718b7bc3e636718f4050836d33e578d6a13d63185933c425f0a63583727f4308cb2ba75b4a759da54b371b7c4ae68623652797d3044e07dcf1a47b4fa0d946501fbcf62be11d086024fd05e61d1443bf547b2a64d55a38b2ff5532fc8a053e2b319a50087a71146f03e8475018afb8a4b5a3746c4a15c78544191a74b26bca740e46db334c9d65bbb22c059cdbe89276b3bd58c6ca2b0c296462b18a45bde91502560f94d7053ee8cc877fc01f96871f9a07f96be68304b63eaa4ce37a7dc0b9c768bab4d5940a216828743f110f17570dea21290c495d085e4a5d3085270ae609b74aff026b958c50311a600be3a6ae34b743ff878ce45dc6e999399e8046053b322f815f24ae46264bb636c5af3f7d6909fd002ffa8643a2513797d71fa070f951bfe503d75e0721ef06a45167d7b5630db53a1a40b94320bb0a3f8d02a097329fd308eae7f9908a6c6f7c0862a5f5f081e84f4207da63f25079642f07075221eea07ea9939d0872db3d709835f44c08fb1d4120ad8044dd0cb4eb5a90ba4675340dc56f61d0a0ba148614f4ea92e146ca88f3179e34a50168db09dc16056e9a217e255a6d1715f2a1618f2d9ae2197b1bb1c186a97aa7157d2c96813e4668b9128fc1828124ba080b131803862135c2487f12d3e284512077f7ee11c35e7d1117f3d7b4113b1c79710f6fb77a10b2da75d106eb973f102a987220fe6777050fa2566e80f5e356cb0f1a146ae0ed5f36910e91d26741a8b9fb901c2465c3e1cf0c8c962176f9e841dbd2bced2a835c26025b90a0551b5802be7412251c075b7b157444d1c1f1239a4983210c9ec97663b817f3ec88189857816cc776ea6301a114c21a035db560e4db165707a6783800695f430c06da15329076257363071e363460651d32ef000000000 ((PackedSmallAxisBook1.atIndex 7422 32 16 4 11 0 0 0x6a35a700d46b4901c2d6880351acfc05f559d008d6b350182d6600285acac04f95930090eb2101285638023dac5c06d758900daeb0d01abd6100357ac0c06ad57f014422fa01d255ea0060bbbe00c177500c6eae501d2d5c003a59b6e048f36b80d462d300305d9b04c38b260987162c1339ac28261c57d058d5af00aced5c815b9ab602b32d6704409abc09691558111a6a68250454505584a8206e334e0059aa9701c34d2503909a380731344c0e2668501b84d01044989f20a04d3cc0de667502802ce5036299b806b7334c0182e640273acc304e8597c09b4b2e40d1665801a2cca704c0594408d4f26c11ade4a0254a4900346990e0878f200124523e023a3476031b98da08deb1a00c6e62f819ecc560435789e067f3118117562081e5443903c488620890b0b00df6212021bac1f03c7783002cd503805faa02020033fe033c87ec060b2fb40c165f2019cc3dc03e667ac07b8cf400c065e38123cbbe0241976a049b2eb00ef59d301c93b9f03ba57340722ce500ec11c801d5a38c0399570e0714ae080e015be81baa379036556e806acadbc017e9b2802fd35b01cf96a403a12d24074a5a000ca4b370202965c048aec9c091218f816a3b1801dd961e03a32c18090dd7f80e84af6023595da05bceb980b21d6f815f3ad8029b85a0052f0b200a4e160011ac2b8027c856002bd2a9c05aa54f00c14a95023f851a00c14a0c018293c81722a7402e444e0056ec9a8077613101622a5d022f84aa03a10934057252200cbca3b022a846604f8c8b40a5511480b04a20018d942e042ae840082dd04812daa04025d53fe042ee7e006120f800ca41e8024f43c802f10770058e0ea00a049cb00609384036706e804264d880be41a9017c83420215266003f64c78086498601c472fe034105dc06d9cb800cf3969017282c202ad056407bd4aa00a7c14c01ca528e02b504fc06ad89c8074c13100e28252032cc48c065d48f006cc116018f422402d2c4300559883008538ff014661f201d0e3c802c6075008e30e400b081b801e2e3540399c67006f38c7011b41860166e2f0039d85b007b28b1006181520162c28c02c184e8044b89600ac61200112e22402d1042804b2880008960f40104c1d001e5437803aa86a006b40cc00c28188010942e80212858004250a6009c813c01114250003b0440007607c000cc0e000198190003282d0007604e0040a088001980e00043016001f4024000ea034002140400042004000140000 0x34250345315453034ed3b8ed4fced0354d5394d83e3d83d4d8ea3b8e800000000023e8f23c8fe408fe3c90a4390a4490a3c91646915969165d0a25d9f25d9765d001ac65dac6398f639ac62e7b91c0591e470480e0480003c000480100c010680104a476d58f63c926ddb763c1513c15284a163dbb7b9ee7d5ee7f44c13047131ee70e7b0019d67d9d6799b6799d6718d635986359d631a0631ab6a5ab78df17c1f1805f178df47e1f97e0387f5fd7e1ff7f9ff7e9ff7e03c0f43c7ec3c00003000020003caf6b9b04feb04ff400ffb040022000224000005de5b966fb966f5e36f5e46f796e59f26f1f2731a334d22459154591745922910f1910d2910d7494d78f63d8f63db1ac61311846918000f83e0f83a4f25c9735c978204832048621486204845d575d1745d1745000010000200c0200004014040180400007044100481004c0004c2704c100274e5f58f63d805fd80602d5b32d5636d5b57465bb465c1655c3466ed56559465595655805008056c5cc731cc725ca725b2725c9000f63d8040100e00401e1b86011c952549008030080402404008003a8ea2ccea3a992de192ddef3bcef32d0b12c5b02c6f3bcef5ddb76314d234b8900388e2156559565255755efdbf54a5dd4a5f14abf6fdbf6d5b52d5b3ed0b3ecfb5d4d6a41806018681a3681a4682599625864d9364d9365d9865d996ed9965c060b00600000001ba709ba069ba70cde70c1270dba0019364d9364e599625895e5294a5295e5695a5695a529525595254956549a26799a6699e6699a66725c8725ca72dca726018620186601726596bdaf0180600001000030000000000996649966396e6398e5f9965f9925f98e6298e63986609826098a6198660982609821286e1286c4b12c4b0802108022080209825f97e5f97c08024090000000000000008d2328d25e78e5e97a5e1b1b1c1b1b47444445090909009f0005000000a37676a3a2a2a2a1a1a10a0a0a5e5805e60c8320b59d675996659966599d673dd675dd275dd674dd474dff74dd675402008000009a7bef79f0bde688d11a1be26872f261cbc6872a5a0340690d01a0300642c000000053ca7d4f2ee53c00000000000001a93576a4d61f63586a4fc1fe3f07f0fc1a93fa7f2fe9fdc007f6fea0140180501a013fa6a501e0440754d5454d4c55556555645554c5956659400594020040200c025954c25c96a2689a288a2288a60d753ac9e278007edfc7ecfa3e9797157900802008007d1ed7b6017f5fd7f5e7799e66edbb6ede471dc7e3719249f49281249249000004e39938e8763b138ea773a9e0ea4e2e134b8512c144b852d8ec367b0dd6ebb0c1ec30988c2ec30c7ec32030fb0be5faf87cbed96b76400d96cb65ba378b8b4e494e8b62838384838bb2c6b2d5b23fa03fd6d6b28b645f646500000098f53aa72f95f2bc66c4c89912ba574b896d2da594b295cbc578af15e200000548a99522a6d49a9b522a5d4ae807e8e5e4000002010100040504030300000809080a060606131613e4e4e4e9eae9e5e5e6e8e6e7e6e5e400172317212221171f201f181f17191b192d2b2b2b4d14d24d3309289144145187180186043042059bd96990461100d9d8d8dcdadcd8d7d0d0cececedbd3d3d2d1d1d1d5d4d4e3e3d1cecdcccc08000c5ef6b02b4a4e6208400000127be1183dcdcf2cb2c70c2fbeeb6db2cb2cac0ae492492aaaa965929a288a17a079f79e75d75d71861a6da6195d9659617596580000ef7b6b211bd6b9ad6b9bd837ace738c5ef7c5ef7974d669349e4ca65329dcea75399ccca71379bcda6d359a4d2673399cca5a000036e3118a4bdbcbcbbbba4bab9b9b8b8b7b6b6b5b5b5a4a4a4000b00090a09000699999783c1cec753b1bce66f3b1c0e470389c0ed078348a4504763b2452200488032291482432020202221220000000000c3c2c2c1bebebec5c4c4c0c0c0c5c4c4c3c3c2c1c1c088857712114337316554432211111100f3797caa0f2f97cbe3f278fc5e2f178bc3e2f069b4da6f080403e0f069b4ddf61f7d2c0082e0bfabe9fa7e3fa60bfa21f87faeeba98fa3e8f8be2ebbaeebbe6f9fe6f96759d675002749d2732994f54d0d53459ed1d57107239000000000e170f84010100402520c86783c1e08509c14160288c45228008a0adbedf09b442ed361b6d86c36bb3d9edb6db023830180e058381daf4ae9c884422111289b4deb5349a4d6b0f67b361b0d9ab000012400029acd7aad56ab55aadc6d76bb8d9ecf6bb40080765b2d96df6db6daed767b4d9ecb65b2d90006800050402010138984c140a050482512f2b94040001006030180c060301f2791c8e3f1b8dc6e3f1b8dc5ededecebebe0eae0e0eaebeae8eae0e0e9e5e5e8e4e4e4e600000800e4e6e7e6b2c92392b924924a6aa68965966a269e694b00b04b0a40a3c5e5329abd56ab53a8d46a30ba7c2e9b0b85d2e9349a3d1e8745a1000000185c2e17419fc5ed6b5635842147be739bc120440082d8b73dcbd56af55a6d36a751a4d269f49a6d2e9401a5d269349a3d0e8747a2d16873e47cf9233f9fd3e9b4c010089c00000f8000201d20a349a5d2693480c06834220d06890120903018102363cc558ab1562ac558ac9e93d2780049a93726a4bc9992f26a4e48b91724648c919312524c49592d2564c48a58d831a90005836014c511409b58003a0e5380004d1329c92f8be0f4b5cd62d6b52d4a52928000c7a3a7294e4e7c5f07be2f83dee7340c0296a02128cc6772b96ce65b359bcd65b2f99cbe632f96cadbadb6d0200c076db700edc04b75b6da00000080158005600558ac562b191ca6472593c9647218fc7e231188c4e3b138dc4e2b198a83dcd5b16a4a52741cc63148418c4000400000009556553a94e552a1428d09400180973e5cb993a64d992e5244a90da1348c00100fdfbf78f5e3e7919f3e8cf9e3c787a29e8f223c7850e14444818002333300766655545444421131b2800000000592c963b0d7abb5dae56eb75bb057ebf62afd6ec362b0d82bf5fafd7abb5dcd9b365ca040d5ab540d6c1830600204000c9931e2c552a54a9530dc76555433222a99881bb0000988a111a99a595e9238e28a18207df7de75c71c59259339359a6da000acd7ec15faad52a954ac56ab157abd52a96db95b6d171b45b404010100c0402b48000166946101084205b96d6f56cdef8bdab5a9442110c4aad56ab55b459ece00010000166b2d96cd65b28984a261289ac964b2596c964b2556a9630000114f94522a813f9fcf67e8a9348643279d49e433e9e4f2773b90a2a7340a04ee753a91220c8892240050a15288f1e38000a14288d162b983060c4870e1429bcd26d349acd2672994ca25128944cc013300008013398cca6330984c2612f97c9e4f298ad4a4a5200360d73dcd62d6c5ad484112421d089c9b9797949191969896919999999a999196989697969698969796969191950006988888889695969494889b06060706008c8c988c8c889a9999048c8c8c9894a4a888ce338ca108c208211cf7358c630005000100cc3c3737ccd4d6d4d5d4ccccd1ceced0d2d0ced3cfcfcdcdcdd1d2d1d2d1ceb52b4a4e51841e2109cd6800062d6a5250839ce0edd7af4e7cf9f5e9d39f3e7d39f3e5cb971e3c78f1e3c3870e1c3700b3ed0b22d0b3ed0b26d0aeed0b3ec8b26c8afebbaeec8afabfafebeafec8b3c00b2c00b3ac2b3acead6b4ad2afabeaf002b3ace4791eb2ac6b1ac2b091eafabeadabaada2e84a2e8bab299a6699a6699a68a179975e79a69e65d70269819e79812c13c198d3cf34fcfd0cfd0cfcfeadbdbe5e9e5e8e6e6e5e7e7e7e4e7e5e702e7e4e6e6e60002021b8e63b1c8c802320300806320502012351a8cc6c0c0600806331a8cc6a33198cc6631178bc5629148a45a2713773b9dcf0783c1daed8b44e26ee773b5da008c46231178bc5e2d15e2e3e2e2000100e1e1dfe0dfe0dfdfdfb9b9dedddcdcdbcdcdcddab3dad7d7cdb124aaaeaa82041001aa0525969a289674d39a694755559651248104106a38d36ea69a6cb6caebac3aaaa699e89c00006dc0601007fbf5fafd7abf9eaf57abf5f800003ec00f678bd9e0f0003f5b6db7abf1eafcdaed75fb4d86d369b4d7ec761b0d9ecb67b0d8ecf63b2d8ec35faed6eb401add6eb75549a7e532994d98036606d9ec765b1d86c36194ca6bf43a17d6b9f5a1d6eaf57acd5eaf55a8ce6773997c8e472991ce673379acd6672190c865f3197cb65b2000cae572391ca64b25938a182061f7d655579479e49c71d71c6c001a5d70196185d756ae0c080fdebd7ae9f3e7cf9ebb78edd3a6ea1400000002b76f1dba000108c18c03d0849928090872108c731ac6314bcedb6dcb1c70c2fbaebaebadb6c26b26a0002699657df2661165555994444877322280055587733266bbba987765551410004003023211008c20f39cee631ac3ad4a4a9094250839ce730004a4df1946107b9ad600004ad2a4800741c852106262d6b839cf7358c5ad6b519263a0e62908318c40bcba99000086677766555553334322218c63083d297000052106319ac62d8b5a549318c6bdad594a549ce52945f1841ee735ad6b58b5a800bdefec02febfefebdefdbeefbbf2fbbeaf9be6f8be2f8bdef6bd6f5bd2f0bc2f0bd2f1bc40000000bcef2bcaf1bc6f000000bbc00000000000000000000000029c67a9c9818d98260596348d2bbaeebb6ab59aad972b65aae471b9004e46ad2d6ab35aad110884421d20874d21d0eaf322bc00af60001817dbedf50c8642a210a96532590aa75229d4aa742a69469a4da71369a4ea793a9f4da6107354b4d54ea853cd54c89532294d3548a21228b489f6f47d9dcee773b9dcec004541a79109e41a1d94ca4a32994cc3e33000b55aad76f78bc69349a4d225f6db649a954aa500478011d000dd251f49261249449a510c86430de6cc966b2594cb653258ccc633558cc9fb62c7eb153060c7830608b1e2c995262b7bcdefb78b123449110180040004040404f4f4b8b9b9f1b6b6b6eef2eef3eeeeeff0ef9f9e9f9fedabed9a142851e3872d15b56bad8eb67af5e95ebf3e756b55a9579f3e610000005a6d369b44f6d13b9dceea567a92dd6f43a150e793c9e4eea766a9d22cb48a9d8ac962b7dbadd5062d41895078305826432190c8643238dc4e2592b564b200385c2bf5fac966b182d18b468cce3364cd9b324448901e3c78d1c34000004cb162858aa3442651089399cc009d4ea7edd6eb75b56cb6b62d96d47a251172b95c2dd6eb55aad56a9b1b8d87c351a8d4730381b5e07030cc1a0c080404e090482c10110381c0c000080c0a0301b362c1c3e70f1cb15eb56a952a54aa76a9b3752a53a74c2ca95280802c64b605eb162e5c615983e60c60c19f467121c3e70814200099cf66e0c19b0e0b572d5eb7870ddbf76edfbb76bdbb76eddbb35ebd9af50023222222222222298c29358b35298a0505000000374237413b413727282730272b048d8b8b8c00008b8015800480800a09090b0908180819080980808d8c8c8d9090908f8f8f0101010706070a078e8d8d038d8d8d8b8d8b8a898a8a8c8b8b00e9e8e7e6e6e5e5e4e3e300000000000000dfdedfe0dfdfdfe0e1e0e1e0dfe2de97999a99972f2a2f2b2f9798292c29282f2f2f2700002a000038020207072b2da4d3293498f6db6b2e974b6592c964c25f2f004be593197cbe4d2f9255eaf58abcbe59b4d3e9e432290c86411f8fc7a3d1e7d8000000000743c1dd3074011e8f47b3afecee69b6db61bdf01807c60186d46bb5decd0683419ece673459cce61e371b8dc5633158a0030582c204cdcfd0cfcece0dcece00cececdcdcccacacbcccccacb47cb48cbca3ccaca46aa6a8aa2a8a9ea7a9ea7a9aa5a96a3a92a4a92a3a8aa2a86a1a86a0a82a0a7e9f0029e0000000000000000000000000a6a9da6a9ca6e9ca6a9b7169b741d0a6a9874698a61d1a6298a6699a6695a6699acc13a0433982619cdf27c9f1842107bdee631addc5b5a5589889887776665232343201020822c9e7ae7a2aa29a272082031436e66db94094295b124dedb000000faf7fafbfafaf551fd51fcfafafa41f7f7fbf7faf9dcf9f1f1f6f87c1ef7b98d61d673a9084a0e1304a120843104206e6e9493936e9192919090908f8e8e63638f908f8e8e63636363638b008b008decea5cebeb5cebeae7e9e7e7e8e7e7dee1de00000000e5dadae6e3e6dae5e6e5ac5669cd86bb60e6d8ac362b075ac5629d4e002f178bd2e2f5785921966af575e532494c75445d2ea74b9dd31188c6df2f97424dd0e8003a1d11c743a0502c1427138934324e369300557e7e8585858684868586878687868575847583838375828382818181817cb6aba9a6aaedaecaeaa279c0028a689e70000259a59669656b6466a99883733336022555242232219a4d26b3499cca64d56ab55aad56ab55aab1002c55d31572b825128944623116943e1eb74e271388544a150e854e392069081a781209048a51e29472391c0052a951ca5442951086000005cf5e7cfaf3e7cf8efdfb76edd7a74e7cb972e1c7866cd9b367f3c7bf9f3c7c77efe3bf1ebdbaf2e5d39f3e5cb971e1c006fdf7775d6f41d0f5a4e136b5ad2b5a1086e084d8842e679ad02d8c5ef9d6599c816f83dcd6b6f8bb18c8dacfb96addaa54a952b35ab58af5eb54a74e9d3a760058af5eb55ab52a54e6e5e4e4e3c7c7010000c7d8d3d8e2d8d8e1e0e0dadcdcdcdfd6dfd9dfdfd8decdcd007c7c7c947c94949494cac4c4ccc4cbc9c9cac9c4c4c8bbb0bbbebdbdbb655110988cc7665550a66baa69887765dbdbdbdbd8dad8d9d8d8d8d7d7d6c6c6d5d4d4c6d38e8e0000c6129191d28b8ba0df00dfe6dfdfdbe0e2e2e5e5e5e5d3e4d31cd3d3e3e2e2dedee1e0e0dfdfde7b3d9f8ff7fc007e3f7fbf9ecf67ebd9ecfb7e3edf4fb7c3e5f2f77bbedecfa000007ac5d2b83b39fcff1f3f9fd0e8341d8d075fafd7d175faf9feb75badd6ea801f19e7c5eae773202123212421201415140a0909090001000800000067656566056665810c810d95c3d589349a59269149245ecf67b3d9ec9d212740003002754c025329d4c9d5c2e974b92c46471b2e1b87878787322828210000006364635f63006056565353b7b6b69b9b9b000083817e7eaa79aaaa7b7d7ba8a8a8a97aa963646363b5b4b4484848486533194cd5eb3594be002fa4b2565491a8d46733a47229132190c8642e992964b2c166b3602fd389c974ba5cb98f47a3f1e4cc7532b64cc7a3ccc6231152ac54b10012d96a725b2d4daa1500054476391c8dc6e371b8dc6de6e771b8ddef077bbdd4eb753b5d4ea78921e31a758b161c18142850a2f5fbc5cc172f74f9f407cb9936656192858a00242424247e807e7f467f7e42363637363634333322222d25252e252525003535082c2040e3438c0e1f397ce3f3953054b15cf9f38e0198065c3870e2f9ebdfaf27909e2c54a95f5efd1af5ebcf4f1d3b77edd3a80ea5faf4009f9f45459e229e2a9e9e9e9e9d9a9a9c9b9b9a2a282a292a2a990707980797b2b2b1b12323b026b0a9afa9a9ae2d2dad2da9002b002a2aacababaaaaaaa9a98420e7b9ab5ad8c6358b4290900107294c529483a3a2a1a1a1a00c0c9f0c0c9e09090c09759d759d757575759700979b9c9b9798ff7dde6f5ace318bdee000015b56d1b56749b9ce82818182818000007f7f7f7e7e6a7a7c7a4e7b7b7b504a507b7b7b7c7d7c7d540eb100000000aa8a689e89e79a49259248a389a6a1861820dcdcdcdedddddebcbcbcc5c3c3c4c4c4df21dfe1e1bae0ba65babac4dfc7c700e4e4e40a000ac1c1e4e5e6e5c3c3cbcacbe4cbcbcbcbe3e2dde1dde0c6e0ddc8aebaaaa62a229a79a29638e48e28888480208080db0df0c8ef39ad2008da3473e338bb5ada5a95a52338ca2fcecdc6c6c6c6cbcccb101310cb00cacac8c8c81fc9c9c7c733c8c8c9c8c7c7c6febb5d55cbbcb5a778987666000534321a8a270000c00259a58a28e48e28a200082181e7de7837434d34d51c7bc7b6eb6492492c000ae7ac0aa9a628a2a269a7e5c77efe1bf7eeddbb76edca152849b5224d80366bd7af569d2f343c02baaaa69a69a279e59a59648a28e28a18207df79041d410ddbbd64c9e7c78f1dfb76ebd7af4dfbf8eae3bf280ca0b2efdf2a4c9a47b7b7ba7aaa7a9a7a73c003c023ca2a8a85d5d5da7a6a5a48ea4898484848de384d34c81862461860c8235d75d77db62b5d75d000330005f9e9e5e9e61606067609e9e9e9e5f9e380000009d00003a00009c3d9c019c9bb366c58b162bd5aa4eb13ab529d3a94e9d1a346951a00004f9f3e7cfb56ac59b15c057af5ab56ab56ad4a3469d2a5467bd9f427cf9f3274cab56ad4a94e9ce9d3a94f9f467d0a1428509f3a74d972e600012e64beddd0c0c00bbbbbb555aaaa977877464dbb35e9d3ab4e9d3a748070e3467cee3365cb93238c6e9d5f6f7efe0bacb6caebaa9a6aa69a67a279a69a29629220010230228a2946307bde339dc73b56b62d0a42508398a52000098979796969594929293929190900000000000000000778f8f6e8e6e6e635e5e30c33d28a1c61861441030c30c2c71040000a3cf3befbeb9eb9e78df700000002edae9e28ae865975d757975f4cf3cc4b366850a14208000fec58015dbb7acdc055a9529d3a5468a952a54d012c0acae38e3a81aa9a639e89e70000259a59249238a28a1870e1c27cf8d1a35060407efdf3d7a000000001e3c78edd3a74e5c38eddbcbcba99999986687765443332110f779cdef7bdef49ce4e039d98c5ef71ca5645ad586100000081860d7df7de71c75c7046c40c308105a69a68081f7de01e79d6db71b6da6596185d6595555553513491451c6717bded4a56929ca318c6303bdea2a9496a4096b252745ce799f07b9ab62d494a4c831cc629080acdcbbaaa97736668776665443321100aa898686647766624454322111111110ffbab5292947386318c420c6208400001484738b4a529e1063108200000062d6a5292942108e70c6e18c42108418c21100020006108000000000019b0f0eeeee0dddbdacabaa09997918171183dee731ac62d484a128398c5294831884008000f7defbefcefbefbefbefcefbefbefbefbefbefb0130145540165d66160196996d971e71f71902075d92591d8a38e185d9f19f29e8ba8be89de06cb6ca70c2caeaac2aec03b03a013e38e78000cf7cf5db5cf45f45b4cd85d7596658615555cc00324c8be2c8360e8316958c6a228aa1b39bdeb396144d300001e75d71c7c77c57dc0008e18709a6867c71b7145a52ad66f9c67542ce762587314a42106210420514041041041028cb2c679e7cb1c679e7baabafbb0b70b2cb25badb66b269a7aaaaea9a9a290299e99e89e79a5824923888b77a77dcc88b99a98765543332110c62f6b56b49cc00000000c82b94821586410c6317c1ed7b9f002a0a7b5ea6b9ae6a96c5ad6b62d8bba0911111199979178777888287122239adaba9adadacbbbba98765040301210) j))) i,((fun j : Nat => entry 36 0xdadac288fdedbfd87d10bf1a55c12b3de266d9da73c94e0f44e64f1f10b1aa210fa0cad30fbecb96112bfb7d53e0e874b62e1f49d24be20c50826e1e8c375de10c01c2ae00bb302fdff3ffa54dfe825f66211d28d862229514700a99b4caf1412ac4a013faf8ec5141e85f8e142a5fa7c1406d29b30b9a038aa12faaa2ca12176e7e41022aaadb1016d0fee130683db7102e845c9131e37393113aaccb21122f96d7103a5e0b71206351bc11fa5b6ce11171fbe910b340a6f104637ba413125d8a51146867a0132a10e80121de87971229c228512120ecaa1246d539b122f21dc0123afb8ad1252aee891223482d2112ed31c4ddff3bd4adeff8a946df0b64434def3b0e58dee7d736bdde78876f112973689111d99b9c0ff9bded71011714b31111c00ae1105e65c0101d4afa01005979c50e04fa1ce0c9a524a60e220d2e40e16337f70f16823f20ea6c978a0eb2a32780fb2f1e730f3a0f4bb0f2e359cd0f45e8fa90f225bee00e39c08c00e2de6dd2dbdb1148b0d04ab5d30c045c9d70bf882eea0f11228b70df9206e00f0548dca0ef96f2dc0e10d3cbc0da67ab8f0c39230c90c216faed0d3971cc40d21be6e90d2d981d70d15e4bfb0ca62bf930c2d495db0c15960000cf8d1ae50af8342ee0b2cfa9e00a14f88090b2120ef20b15474040a2cabde40a20d22f70b040dddc0a03bf1e009f7e56f30999660b3092c5d1e90920836fb0914a9c0dd8da250980899174b8082034b00d7e5aff8ad7d9d649d088d3d9ca1718f83ce08145b01294bd9a7ea4de8d36001c53e1976087eb413f083020c8708f796af707eda426207b73e2cf078ceedcf076eb6361075688e3c073e5b917071a1796007262e3f207140c417d5d938ca607f747efc068ca01d30613bd81b000000000 ((PackedSmallAxisBook1.atIndex 7422 32 16 3 7 0 0 0x2e67b00bb9e602fe7600bf9ca02ee7100bf9b602fe6a02a39a20a9a6582a698a0a9a5f82c6972053e59014f956041e52010693c041a4c017f922041646010590e041e4001078f204163a01078da0f8636010f8ca041e2f00e48b403922b01048a403922700b489402922300a688004761d80e586c039618811d85802921400a4848087a0f01bf82e06f60901fe81809da03024e80006f5fd817e7ea0595f800e77d20599f181157bc0439ec00a67a40291e700a47940291e300e777e0291dd80a476e060dda011f75a047dd300ef73e0291cd80eb7300299c9018571a05b5c4016770205f9bd817d6ec0591b9015e6d80571b401646c80475af811f6b00295a980a669a07d9a381f7680083d9c81f566807d59781fc65607f992827e63e08398c820f624083d8581fe60a0b758001f65f405f97a017e5dc05b57481645ca04b57000a75b207396980ee59a02996380a658203bd5d00a556a029d5700bf54e02fd5000bf5320ad94983ec51e0f91458107508041d3e81174ec041d3783e14dc09b93400a74c2029d2d00a64a803bd2680a648e05f521016447c02991c01f546607d91681f644e0a591081fe43603390a80a741c029d0380ef4000298fd01643ec0590f900a63d805f4f381873c007d0ee017d3ae05f4e90137396029ce201f737a07d0dc8176366083cd6020f34a083ccf017732e083cc8020f312083cc102072f60818ba80a72dc031cb380c72c00ad8ad01072a6041ca6027628c02dc9f80b727002d89900b725608909382262420c348e00a722a029488013621402988201f420007347d80a61ea083c77020f1ce07dc7002171b208186982d619a029c6300bf17e02fc5c0107162029c5500a714607d84e80a612e029c48011f112029c41019e0f808183b00a70de02fc3400bf0c204382d80a60aa02982781f3098029823010508202941e00a506e02941900a505a029014809204e01cc12002c04000b00e002c03000900a0020028002809000a020002807001901a004406000a0140024048009010002803000a008002801000a0000 0x4000000000000124900002482103000808102042810a142850a142840214285034c0850a142810a16ad3a756983a60e983061000000000000000000100000000204081020480080000080492400080000000002040810204080408102040810206101850a14284040c0850a041830a142850a14283020c183034c083060c20200042850a140850b6406ddb6db6d74002db6db6db6d1451451451451451400c4104104104082b020b0b6db6cb2ca8003a0000030c30c41041041041040c41031030c30000000000c30c30c30c310410412dbedbedb6d1020ac0820afc30028000a6ca64924964965965c71c71c71c65965c71c71964a983060c183060c1052a50000000c183060c183054a753060c183060a983060c183060c0000000124b976a3870ea2f1e316239bc1831a4c9a45c81020408101224489122448912244891270d9b122400000000000005d75ef5d75d041041042e8a2c31c6281e7a8a284092492400000000000005d75d04002400800000005d75eebae5e0424509111260c17ecd9b30e00007000000810200810204401023060cdef66366b5528c6325294a5294a5294a52000000000000000006f7b06c421080210821084210840000034e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e912244821224000000004a52006f7b108004a5294a5200000005f7b366c1020408102000005dbb76eddbb76eddbb76eddb976edcb972edc0fffff07b96ee5cb972e68b9a2e68d16eddbb76ee5cb96ee5cd1a3468d000000320408102058193254ab2d1a16ad2a04081000000912244891224489ddddd4444444444444ddd4444ddd0000000000000000dddddddddddddddd44449999900999000000000000000000000040dddddddd44444d4444444440000444aaaa666666666660000000066666666688880000000000008f8200020000020000008000000000000071c71c71c7238e371c71c3cf9e79cfc000000018c63000000000000a35b8c6000000003fffff800000000000000000739c00003e631800000000000739ce739ce00000006f7bdef7bdd2946b694a5294a5294a528d6e30d6b700c030006318eeeeedddddeeeeeeeeee222999999990000eeeeeeeeee99999999999999900006aaab5aebaa9aa9a28a1f7df3cf3cfa0fa0000000da0d7ca2c6438c0e303873658b0810ec60c162c4070e0000000640008664c99c80000000000294b5294c6f16b5adbb590845ad645144e44e45100c3208209249208259659654cf3e14103e26db145000b29b29555569a289a69954d34d34c514410410072081161145728a0c30db75da2876698000003f27f2830c3e6315ad798c5ad9ce40000252a24e739ce7ce7273cf84a28a28a28000000000020618a1861881862492410410000000000002529346318c6318c694a5294a52932649870e1c000000000000000000e1c3870e1c0810a0408000027a75d76db6c28420820a124995c7092d34d34c90802400000005294318c610842800340084345298a529364a1292d72c00190000000005d45cf28a2aa6db6db28969a65969998e38e38d34820001555555555554c31530c55555555554cccccccc222222ccccc2200002222200088888888888888888000222000000000002000002222200000000088888888881a00000000000000000000000000017c387bf7ef870e1c3870e1ef83bbb99999998888888800000000000000000088880000000000000099999000000000000001ff000000007fff2850a142962c583060c58b16000000000000050a953060c183060c183060c183060c183062c58b16040001600000162c58000005800000000c0000200000000078f1e3c78f1e3c78f5ebd783060c183060c18306fffff99b999bbb999bbb5500000000eeb6db6db6db6db6db6a4900002492492492492492492492492400008e38e38e38dc71c81c01084294a4210842100739ce739ca5294a5d9765f2108423de18c6318c6318c6318fa5288002884202043060810201020408102040000020408060c08000000000018340f7d5d75d728a28000028a28a000000000000000145145145280002801755d572800f0000052946518ca5294a9dddddd11111138333330000001110000410410410411c514514514580a8071c728d34a28a34900020009a9aaa9944444222221111111099899989999983333331111113333000004a529529494a94a4a5294a1ad6b400063187e0091224489122442810a040800a0c993264c992428503060c7d2a40c18394b12949ef7bdeb5ad294a52900000024000000038e38b2cb2c924924924e38e38e24d245145140000000f3c492208200200200000000200000200000000020820a6db6d429933366cd93c644891c2448912244801f408142850a1449920c1835a8509224489128d1a3468c012800118000000018006000030408102298a5294a504a5294e7344908420080014a520000014a73dcf7bdcf7bdef749f2085675856b5a9efeeeeeeeeeee544666666666000666006000000104100000180000000009279e39e6fbef72471b6db50411638e12baaa9ea1041030c30000031030c30210c30c3db6d9f7d138e8adb62befbe1821aaaaa7b27ae7027000000008091240a549224993468d1890e1c0c192183060c060c000000004604081038c0c10205180008d1a3000000000000011124449468d182041861860882022000000000000209657b97a582596db6dbae9264b8417084078c0294a1846bdefc420e7364d0b6dd340412800000000000000000001451451c71c00400403cf8618618618453c584514f3cf0003c000000000086184a28a28a28a28a2a128a2871c728a28a2871c52853c000028f8884210842104a5e94a5297118884211d07000001111119999911999111110000000000039ce739cf084210842b7adeb5084250840010842225c8891224489122400000000001a000060014000000000056d5ad2db64091c718642d2082482492092482494000000000004d8d1c71c8924924acaeb4924924a2aa28a28a28acb0f3cf2802492514d32492498669b779e99318614514200014008000000000002a96a73771c977de1ddcbf1c6aaeaa9b6db6596592a2448fb1604942c584891255695162ca860c183060c1848a14000004a10800005000a02800000010528000004210000121428000081020a1400000000000000003060c204080c27709ec203850a142850a142850a1428402142850a04285020408102142850a142850a13d7af5e80810204081020408102040810204081020408102040810204183060c183060c183060c183060c182ffbf7e7dfbf7ee021400c10410c10820820c2082080000b69a68a000c1a41aaba817ccccccccccccc0cccccccccccccccccdddddd1d1ddd11111111111111111100b972e5dbba74e900000090000000000000000244890408109366cd8204240181428d9b366cd9b366cd9b36081020408102040810201a74e9ce0000000200180000a952a4c993264cd1a3400a952a54a952a5cb973264b952a54a95380408102040810176eddbb76eddbb76eddbb76edd88300000befbefbf0c2fc2f0c30e30000c30c30c30030000000030efd1a3468d1a3456ad32b56c99324f9efdf3e7cf9f3e78f060c04081000000002040810200204080400000103040e10000671e3c58b162c70b2ce2cb9ce38e38e38e38e38b01c71c8e185c86186185c9cf0c78f1e0c78f1e3c78306bd7af060c1830204080000008000000000424d2492490238e38e38e372072071c8e38e38e38e18618613054a52b9ce5fb755f8a5294a5294a52b81294a03338331119999910010001110000100e9a66586114524d3186186186032cb2caaaaaf3cf32caaaaa0000002108420007bdef94a4f7be5293def7be5249249248048f48f3cf48f3cfc4f48f1c73c73d24924871ecd341c71c71c71c71c782083c83a9e7ea78071c051451455400000000000104100100004104104003b51475b75d701041530be289b6fa9a6e666f0c061861800000060060003400069ac9a6aa69a6b2cb2aaaab39aaaa69b010000000400000000a142850000000000010000033801200067cf9c78f1e3c5891224489019f3e74f9f3e71e3c78f1e3c489122c48e162c4891224017224738f0c183060c18306bd7af060c1835e0c183860c1830000080810078f1e1861892492492492492491860238e371c71c72072071c8e3bb9999999994444411141111143411000000004441111911111000001000000461865965829228d28a18618618514514514514501c81c6dc084a108021529400842a52bca086ef7dfd77bdef2a3871c3a70e9c1e64c9d3264c80844c993264c993264ca952a54b16880007000fff888850010055511080107bde128005294002800001400d8c63d738fe0c6fbbef6bbdef7c1efb5ad6b42108420f194a50000012244870e1c4860c1c3160c1a7cf9f3c3a4481c3060c1860c00000063060c1826142850a142850a1405bb76e3568d6ec2f5ebd7af7efdfbf0a142850a142850a140800054a950054a952a5402993241830a0c285550077711111111111111111111bbbb15d15d14515d14514518a2888222451000000000fd555555504081020408112244891224495000008102044a3468c0c1838d1a3468c0c000000000000000000000112244891224489122448912251a3468c448918d1a346551a3468d1a3468d18000000000000000000000000264ca8094fdfb268c9fa4b366cd9b331a34489122448912244892caf58b01820408183060810207181820400102040810204063018d1a30124489468c0491224448c68d1a3468c06300000800204000000000100000230000000000000101027162c3cc992c5a8d19f46b0f1e3c8d2a54c3920e04081028f1e3c702040ab8f1d3c7023c0819004081020000000079d7b78a28ae8a2924938ebadfae238f88e391f7dfde7a74e852a54a952b31a3498de24c9952a352a4b161a000020709de2f701060c183040418305fbf7f05fbf7efdfc100fe04081020407901e3f78f20408102040810344080f003f7efdfbf7efe03f81020407f02040082082082a82082082080d00033cf3cf3cf39f39f39e69e6bba74e9d2001001208480366cd820400d9b3654a95366c1020204080bb76eddbb76eddbb74c99325d5ab3870b992eb4b9c3802edcbb72e5cbeebaebaebeebaebaebaebaebaebefbafbaebaf002085082cd9b366ccf1e3c96f1e3a74285224a952a54a972e5cb972e50028006261800d0e1c587000109a347cf9f3484f9f6ad4d172e5d317be92f84104100861861861862de2de28b7df7b6dc30c30c308bdeba7af5eba7af1e3c78e9d3a74e9d3b74edd3b76ed100e3c78f1e3c78aef0000feefffeeeeeee0eeeeeeeeeeeeeb1c70e38e38e000000034aaa85f86138e38e38eaadb4bb731084284044200210902100435cd5adcb5a42103060081001003389120338f1e3c7801e3c791cf9c78f14284891200b94a725293d6b82d6a29525298a5294a0e739ce739c28a28a28a30c1c5145ae28892451461861c71c618c3000006586186134535134d34c0af1aefcb2aefbefaaaaabc6baef115008000777111111111100000800aa7bdf4bdd8d6b56d6b5ada528005e97bdc0d328caaaaaafbefcb2aabc6baaaaaaab2aaaaaad00c30c30c30c300000000000c0008d1a3000000046000000204080000008000000c0028d1a3468c0c1830000002044489122448911e3c78f1e3c89122488922a54a1428483120c50a140c14000162c5b193264c92a38703060c58b0e001000204080040408102022c58a423468a3400048000003ad4ea29249289a69a69a286238e8ebac0000000d37d1d69a6a18e11c700a55555545145861861305312c1134d1455555480485b132ad5ad56c5bbcb1a80000c183081c2038116042800f66ed9b78f1d3b36edd5ab480d7b35ead3a74edd9b74e9d3af6ebd7af66bd7ab56ad203467cfa7468cfa7468d1a33e7cf9f366cd9b2e5cb972e6cc249091404080020808a0202e5cb972e2c5ab182c58000000a282983468289000070001873e7509d3e76ea1419339c03572d52a14285ca2448d12178c993264f1e3c78f192100a992a7eb972a7eeddbf76aaf3fbcfef2da439030c0c269a3f239a3befa28a3bd75eb5e78e39e35a000002112092c92245d74102175145104104cf4ca28a200000180810004201050a00509122c48d0c182850a0005d42851b56a84e191424489368cd9b368c60c22306094e3c7d2060c1830000c00003c68f6e78c1a3074c1e1e3c03f5ab5e6078b6fdebca952a8eb56dd5ab56dce38f3c38b4d34cb2cb2cb2cb00000e38e38e38e38c30c000badb6c9a69ab000980028aa8a688679e69a60259248c71c79d3264d98ce54b951a3498f1e4478ccd99f0000187061200407061418508041850a0408109fc07f05fc201020c17d01f3e83020c182fa04081060c08101fbf7ef803d162c925244920a14f050a6889a3876e1a3bc71c71a80c134ebbeb4edb2cbef4ebb2bb2bbacb2db2b4c034008020514024b246180df4dde4d34cf48f28a280d9e794410435820659434ab4d746d861b618400caaaaccf3ab2aeb004279a4f2466e926bae98e5badb2cb6cb2ba800031c3129103a4c30e30c9e89e634d365ce739083094e0c64cd8cab137ad6b5a5a95a5120ba1095a500280c007fdea51f07a94a072f7d6317ee739cdf7ce631bce759c5c0019c642106e6b6cd6d442298a54b934494a040225281735c1609462a541ef5294001d8c735ac588461090942d095254982373400056555034322000100000000a95554055555400091b72492491b0c00c00036db9999999cccccccc99999999baaaaaa00090966000966960006000966960006000000006000009000000000000006000011988777665551413121111111000000fffffffffffff0030000000442aa55503ffffffffffffaaa00050000fffff00055551555000655558041f00ff200000000000000aa5440255aa90010100a944002580410a81080412aa0401000000000) j))) i,((fun j : Nat => (PackedSmallAxisBook1.atIndex 3429 64 17 6 27 0 0 0xcee61ece53002479aaab545808649b00d4fc02177db1b93800e04d9f2d4c6021c076f352b008608766d492026a2709331e409a5d574d45f027593dab31180a44b326d42c028b21fd350480ae05008d3f80217698334f78085cacdacbc5022094e832eb0085b4590cb930217270430dec08672510c3630220663c32d28085e504ecb310217bf0932c60086d6402caff0217ea70b2b98086886e8cacd021b2e4fb2ad0069b06e4ca9b019bbef330a0c0674b7e6c26b019b6cb33094c06d02350c23b01b660edb088c0680fe12c20b019e8a2fb07cc0674a894c1db019b31243070c066b8a0ec1ab019b4f36b064c066c0860c17b0155a85c325880536f41ec14a014dd792b04c805345f06c11a014b3d07b040805324ed6c0ea014c19b5303480430defeb8bb01026c183028c03849294c08b00a11994b01cc01cc7eb4e057006b3c723c0e4085b5b22c82000000000400000 0xbd13b3cb0602c892399b889558847e142b475f28586679088600018959bdc57522d57b49f42344d37a2552fdf5f485d9b945b560443c48b541bb2ae3dccc28375f855343259631169eb2e1a0ce2b2d7f3323fc2f1fb817510c1c7b0655e6603b62050477f4801f13b50135b79000000038b58a72d366da23b37451bc19471b77033d25e156a15d7d9a178572760e1c171b82b2ca2199d83e61d739987aae01eed45dacd89a666735597ace4e1feabf7f33791e30a4b781f48dd454666a6c709a701ef6150309bb4b0b59232dd45313f65ef57960436c50846c924c3a1434042908971b3f01100d521312bf1490ed7bae34c8244b97ed628332c88c1ed91a64fa04a72540b2514c0fe736000000071cbeb16ccda04598320ae3c18ea8c540904decfb532c545264158e9d94b359dd0ff6a91db606dd3eb306530249827d8f57f4b5107ff233c73d8db19ee359fe7c54db07e8ce720208c78264d13253a08ce089466d1d287442f012d837a2479452316017b647da5d90064623ecf308e336fc30d0960fcd6633336648cb58752da8fb8a5195f266dee086f4631ed044069a49d145104c3a89800cbe8400f8ee4006fe64dc3e52320cdb8b91f3055868c4f9cd76399765cabc3e747c47b4f36f693745c94f816c82c26f789b181d2599d008814bc24c58b8921f9c1b73b9c92b8c31f11c6463a60917545484f31af13526804727e110f37f40000000e91d2426023f0465e783ed0870ca3a980448e430c9d10e3894e0cef5450b85e6b030547f05a782601acf590057b860c16dcf0ae966501e9842000000000cb8b532e16fc2caa9aa2b11e602930531268db0f1c3923c1b669f75dd4364532ce8f4a948954a1784246e1b5144253eb8f2408b58154aea38dc8ca65338693d9c62508d027441225a3fb4ac73aec460361fa6c413f4553f44b3d3b52133343328f2f377a62f808492c89a8e26da2a91da7f39a23595e917ddea5dee8565dc3d0d58c7e0057e011b57c684552aa3114ee325b52b11e555b312351cf26350150cf4e5287d6d0cc4a66ad6325d224b7594e069569d52a50ef4a35f9270090b0e5e2c84c6a0a4c164ce35c85f7a5dfdcab35f446093d52867d2b99d3a01586923af17529f54d924d1e5175a620e26d7d3fa74f469c575d616575e3a178f26b51aaa75bb155d6d877b988fa49565d339c489b16b6eebdaccfea797c8cd50e5df52bada54585884a7b6c866745b3792a10768296081b504d47b6e118f3d49d88c40d19e7822685a2abcdb84beea8036af600547d9007251cf6ad3149467b8f0dfa12d6c77cae165f2a43160457f8637d26b4d56e002ee7ef47424b508383140000003c8f7c8cb4eab265ed8c73de2fc5cd7a6dfcbcffca36bbb04be7df5c82f5d8303c98170b113b5db129e57d3adb0da2bf533c8fe5b3e744f8e3fa7b828452b93aeaf9997d30a17e7c09c10ee962fab292f72acb76856eecdd3325cc4b706dd1ec51c426d4b4fc61373ad3748dcddd0329bb04bd306d2adea3ca9c0232655a6888e7b21f9bcc46ed91b199727c57cc5c13f15d04796620efee342fd79808f547017d4bb02f61a0000000a7aacce979229a3455ca7612b19e12aae6b80c99e5e22a63fa7dab09e46886bbe9d01c165be4108a7673e3b4e6b8cff3ca20e79e8a33586313fd8abf418e77504794a6dfe62c3b6907f6162e80de871f6f17524f03509e04c35c622c3f130ae2cc8282ce2c915881219eff927903240fe22ce2dbe4366d568bd76b62635a347e81221be932053307f11e68643dadf50b3a4dc10c7c21f1b8805ccb0b16ce4e839247c0984778178ce09b7625232387e83060edcf68cf6a1f4d17e04c952985de21b56c75ee0519b90f5575fbd5593aa569effe19713ffa5f8ef6ab61df9f7c61e2823dda9edaf29366e4ad04986ad2d6ba90d05686f3665eb545ceaf4d301f21380000009c02bfcb32dd22f80c30cae4f8095acbd7548284dc5cfebf3a7bda583bef581bc400ae6e12a69f11e3a97ff9bc770ed322b6a0b96c31e99ce5add21376022917e3ac603ece1a955902125d60d777292b15932c7928dc64b414d461dd757cd8218261314c0f599503172e400000056422421d4ec0c3a9ed7798f4af9a8f4e47ba2e43d155f43dca5bbd23b6750193d5a8a7ad2e419b9a19305c08437081fe7976ee382b1c4ded5eb1fa95520d7ac0fd925fd7cfa0af221a2f58f0b6196786b4b254c340535b9a4b9165a5529301f0f4bf0cc92f0b9a41cf931607fa75557a6948bef75d8bff97faa495af24e53cf8cd4358fb9133e0a46e53e51ebbaa461c67988e5e24f054d5229a2e4a3e7bd278e25499f6f92d415d4b0bbbd2a66664a6c0511fc94e410c12c000000b49e3ee90f34d92e610a0921c7734e0a5c9be626440c858d87cc60532b58d1e716309ddd84cba460020c160100e55723f96ac89252d5fa562320256596d1578a1b599e94d75a66b5bdb0b56f1cc955d3add9d5e276ba2205a7d4ca6a9b979a59bf26937ab1a4219167ed9d99727bec50647df28f5af562f5803896a9b9d570cdaef5a1025b4bfbbd4997c6284523102d779107d2d09a8ae2997530e33d13c26c697c749b73d78da20aa8c416865b034cbebbbb5d797e8a748e14c0cc72214f60f0be726841f42c16af91f3f006f5aef08a5d394e4e7451a8860c65b30514bd01709680000024026d713746c6efd15b4cb09586cc86fd374384f2b9c0c436de652dced221e7f6853bd8c709f44f5f044d9e7f87783f02a91e2b245111a6d93bb37c6183b2128bacfe719684cad0428d53a0c5372fbfd7330f8238c344082f11438af5cda9b09aba101c297385dc67bb59a93a7369eead1f7051061a9e6a8630c3c184b4cc5cfd759bccfcf653b65556b554558528540750d4d85ff90875404a3b3051afd1f35a3718ddb8284a8a4b8d1db30469a0acd1b07f3249e5434b53606858ec53bd9b07f7b9408606f0000000bd9ae828a08e486ce1d1ad794c4fdd4b2eb61e4c71f6326d801498668f1ece2cc7b24ef320893064528a127494c3921510c292801ef68106873a805ece14980a6cecf1b634444b0bbb3a23941fc8b5f84327a4f744b30bd231153c3bcb17272941059d47812fe6382bac9613c44807bdc19141cd2c48f33314d29c03a008f0d7bbd47cb51412dabec726a750b7b74c2ab5190997f6d1c7886361a739294a553b4fb091489d0380b0d922b1bb372f17d0935503e32314f21848349e9b4cb2b3030d8ff47a13aa24a8450b7dc242c48074a015e7178bdb06fdbbe165a3c46a15521ef2e78202e7204e09e0000000985f43dd9dcf76bb70d1a9b1f564e52d991d3815d417195570b25ab1c5d5330ce4e65f1d68357f546c46d35f7753f54c651b65873c624c0e47b22228a52c78733a23401bc73cfbe26fdd508b883f1fba6286e67d77938769a72d1c5bf2a6133d25256f981d403f7748b51ad0d1c6f3df1194ddfa292e19d38ab095c560ebe547544b8a6d4e584d3f25a5de39120b6543173151109f942822bd070cbe1b02e342826ed0000001d7792c687481172ae7a566e5218dcb0a716b92141ca264bfaf6118650e44c42f90847384d804050d2b696914fb5234d714aaf1ed14e8bd3e58edce653d03955a2e1715154457efd0d5cbf410db9d08b68f384b03cd6a4912f6a7acba4b612c2cef0b058637c3cffd69143e4dd469a13e04d823cb31927f7c5db98d9706f9685ece45f934b57db192957faca415aa21bdfe2c5ec728dcea5fd729d361c31d5f53388a8d0f18f2a9f78c9e4ef700000006c027116f04f84b96851f471448e517d12c69903b85210b041501d064703845e42d726d061513c03d22337db6f4ce654e2f455448a854f1ea39dc6a9686333a840dde8522b4af409253c8208a1705aa1d823ed5647e76261b60a085d36c913406f43ce63b0b6f75c0fa82b07aa11809cdc607e96f81e2d0f02c2cecbba4482af1024aa5d1248bbfa2047730e55f2e716919315da694bffac6b13506148a428e5520d0cc540366fe000000a68340d05c53a6c194f2b180e9007f9c52dede139a5aff0f91750b6eb5f19018b1106b3977950dee92820f7c4da6c00cfcc0130aa283a324c07b2ee0275131a903a82936580021c029e46c04d6aa5eb325ade92eb63ae9babdca657fc8b6d1c84956cf2ca6bec8d0fff263ce4670d5e867e17e3e46098b0bd8319cfc31c1e296632154af311179c01a9d12e10e518d0f4e81e39dbe05c7b487dc40761d554419859eeba358458bb2eaa16a9f3e64529bcc95c991855a3372315065981d899bc9daa1c2b1e8d0320a60d04524d907d0b767c78190857999d284daecd56076749e173abf899cfa958e07c1e6e275435dce91a9fe70ba2498117b800468c7905f250418e821498432fc81d98de7a0aef5be4f2d1c31659d128fff85a276838385516ed6315b3ecca9497639549d0a4b831a1c970c7a2a45e60ae2e2cdc00a34540000009ce9c044f19d207bea4fa37247c37be420c19234ae8911f52896f07c4f352fa5398b8f5f2aca445953f1f1e1f39be0f2ef9e7761073a8de1a0dc6113fe795a770accbdd83e0b739d042e8473c9b811046d8b459e851e0163c75b519ba5593e77b8a545745f3c1530e4d1165c3b49180806ee8ae38c3fa9939c60d011a66b5e6730cd6d8d7f534731caa456f872406948ff94c05e842c1d27f806c60d8000000ac834049568248d2cea0798e0a353963c96093a84809acbeac6eaa8c5f1a40308f65955f4b8654c82301d9b11d84b05e261017147c0b7a4f018b9c84e8eb02d03a422dd9215123e07c51f82620b000180d71c14a62ac8753d91d4526da36d3322a774e28da9f2e97dc2b15203a35014664453d683025e282230e111b1d12128b9207ffa4116c5d0fc319049f52000000132fc6031ff21971b60fe16e083b73e873f4d2157bbf66d3ad67835acb4f578cf055affc68b885672f706897ba6566235ecfb75f307e95af1090984684cb5f80e967939d98891ba976dab3d0cc3b7c64329873d4ca9eb296a6c4743c4e53954a215b8b521a363efcdf2b65213507eb2a97051ee05f118971089b1939d9de3ba4c31091ae455db0175ce912e60013ef7b0c64b92c963c3a1b7b31a69f32085329b21528f1a102e808000000ccec6cbc5838abe64b9b983946e415546f195067844ee0a0463dc8450e449df65f5022493e40dd3cb1efa9a68e6541c15b99739ef39b9d1da29bb5114ff3094e3561465f8b3e6228428f93c0f512ab17577aa4b97958d46fc876739e65bd3c2fa95ce6a7c868a77ef978326a77c428663b3d9e1a85990a419c453278c58d6f378761ca1b5ee483566c4156498a592442590161560423204a650b512e311e6d16e3f48a9944c2b1de05501fd2aa7a135024a2622fb26f2146765dec5afcbae4a46f39938c7e9f8a59390f3317ea9886bb9b26e237b4495019b76650fc1b74233a4d32eedd9bc05a47e3e7a1f7d9c046475ad3eb415c0322b87ed9c117445f2a382d9cf7d601e10a2ee70493efff1a1c5304c56174baf31e36938b127b67522dc386e3b9c1e56cd7b2185279aa2f7740966c690e852e605ed19000000229d480f2574288a45133b0eda4bd558ec4bc86398473ff30c9b332c4b3621255a23030446f1539346c6fb4963c34aabf301606b35eff276d3e962e771b81368b9e53fc15069be533375979531d428bcdf13903e7965a574448da2a40d910aeddb8167923f1b2bdf2e0fef963c56f5c05bbae959a82c1cc55c987a38b4b9291d194cf7cbb036258ca551cb7914e428066d3f70305eb0972ce78dc101c5d3ee52c9da6138fdd0854398344d5c11501f0744a4c857cc230d47d08986c0f0c6743e86282a60940ebf1b06335981bdd2a07ac56255bb20320bf00c2e0a05646500f55b81262200110e800000000b11112413a401c71a0ece8b091507847d744472af0252a930f53cc12dba10901fa427b5280e2e64879c89836dada0bc5bf0453cd82103d006886a1f480f012323003f37000fcbe232d1e06e24f0534c0404bf4a00194400000041ea52a0e3a0ad510c566f402c8b97e5a6246ecbae2556672330a35c158ec0ea1bd164fecd2155de14a3282e47c3c02053da0dd9cc060a60c2e316917334f8fe10889b4eda3be42c1cf0f38d16ec4642d8c2739058848044186e19e6f864ecda2b7e000eca6edde186234f4d7e4892d44c1f64e5e51962ec2dbd71de74b0e659597f8e0a7cc6f52497a2f79eb92a1cb68fe3ae3ac6299fc5188de9f5a5e847d0eb7bd2534258f8b0a07694793b31991cade0cd22874672a5f30243c96184c47829342ed84927ea250cf580045cf740fafca062270873ec443f19d01dc08f0e81b80216a782a5b8e09bd970bfcaf85c8e001f8efe0000003484e813ca03c8da576704c56320e878ee5004fc2f987ab44132cb8c94424c494a26e3693d100d0eda6fab45329ba05385061e123f8b207142ccb2e12b44d0ae3cf83f3f7c0e1cba046119001a4a800000221a7f125e3e97f6a2ccace01629c9d7121398c93557e315626c2a6c72c75138f6cc1c9955ee2ac362fb7fb376cd103b79765b42b32d681d97d99333572d3d94318cea35cb6bd32b3ab31f1917c52c897b1633f0d314c561652a7898509247542324d50d908f49cc50dcc4de68ba67f1656406a8acf5bd4f4d6320fc1ad8a4ae4c16be35b636b31054b98bc9aa83894f3f8f1ead1edc166edb6806dad281cca93c16566c5526cfb187667b78b30d5b11e66d48ec19344ddaba25be4912936487f542439c39216677d09bb96846d0f41c5ea9ed95a8fe9fae7e7083400518a0693d8fbb79e7cd7ec3cd4fe22e0b0916b9828b10c72dc0763165d5cb57506c569b0530d8990d85cd195c324fb53e1e75e45591b7ab77a65553e319066d65ec9222d40a60dac05c612898aad099864156492c0b70203b580000026e292195dfa1bd29014d7e24e4314fd30a87fb9a4e1e6062731cc46770159ea89c365006dd2634597123a7059310a2ee05d55f84bcc3749a5f50182f918cdf0bdfacdb26e5dd134af4a371893e42b6194650fe79e7265daf7dd035e081ea4a57a65d396edb70273664559f574d50ec03679369b928187c1a22a4630a3d17a28c829f0a39eebb9c6ef60000000a78330488dd19f88260f4cda462d72825fa22cedb7ddc7fed7352fd3696f432a9e01d3e0a5488a3ac82fd59bf378fdba8806dc8a4a67405d281adb51027ce5748da27f116208b9508d4c72951651498cc31093fd4f0f7fe90a5b32df47e15f20ec3f17161e351388fc4ec32ebb9fef502fd194866fc0f2813288ac5684465c4492a5c7c6ad34639d07f1a029b7b6f41ddac31ee693ef11fa1988b429c41d6ce16bd2f0b2e8e7dc012429ba4df43add07713c81961fb96d0d5c89fe4e1959c700a502c042687efd0caf4c5227424935b7ecc500368df8482694e2fb174c9cd60b246976ee1f90950518e515583a0990cda6643e0b5671753b4bd088d2a541bfe19d9dcf05d5e9c1e7ea822beae95a7840000000dcef375e0e0daaeca794773e68faaf73dc81f9b9755cc29d2a5801c929fd3c1228d707abf5438da8a69a558af5b3354f91d89266139868c783d2e56fcecd5c46cc4959bdd24574d05bca9e2feb4118a10f669039ae0b2f3d1c0af23731479c21d6e018a7f704649c37014a12c3cf249deac384277018e14a72400419f31177e610317a098838e2460d1cde1edc388dd1b6e6ba3df5f21cbeac678e9ae2e467f0865eb3b752c01246c8c63e456a32fd727b861b784ac196a8538c53e4899a3b69957ce6254ccdff83be1f5eb5cd50aa4b97a4f9d7d923e1c17d4ba614cf9a186c25f9ae0000009d1a19d83f62aec0c0e6e4abd3deb7be06ee926ddbe5f58ed827eda2b308ca0d719ec79a98ab56bb48e2b2068faf2cfad26cd3c7a170ea33e6dc99ffd11e05c23cd9b617b8ab4cc3a2bad48a837813bbd60d8626f085b3e72476ea197fde3efcf2f937e7630fdf2f57eb6291e34b71dd0efadbf264d0c066c5b215d9bdbec9e67dc10c72bac71dd56debbb7cd4b0a924a5c6638ba17a75eabd0000002f158b4660b535c1f92ec1a4058d140ad1aa5da2f151021c47db0630558d554b0649791826397d8c3e4994d86c8abff28767fda01afd96e93b7d0cef798a0c6e764567d0d65b67b335803900000013a2d0e775b104e60de8f4a1d6dadeca6078c7c18fc94b39c83691c9907bc7ac74c67ec31dee372106ef1f904b149a5df1ffb5ef66ece88ea1f27c76e2c390e5503ee50d22cedea0054862db614dc8501dda64b8c75cafb63caaa4586b9c6f58dd479ceed465ed770ddaa43deb20421c2c1ae59f38e5387cc8f865bfea35bdb5da83c5a57810682fefa737f3896e458562f7cf4584412949a4f2c4f7dc4e4f94ac5f5fc4a822c03b16d9a40eb83894dbf55f103853030a36927c26914818c14a09613cbbd05fbca0fbb1dda4bb3c35ba2ed6b05d19ae6a28adb79ba4d8e4a2422f95163f2846e900000082795e77ea876dab009542378068fa7307b0638a9e51c34a408a9e2fda2353f30c46d22e3746a71f84d98a5a98846b927b6b52c07fde83e05c558e7952b1164861364111e4345e2a2a2c1021a494158cfbba98cdb60a55b28bd3ad3f2bc07411bc5e30ac14e278a6526b1432a494729abe617519565d4fe8bce21bbb98fdb40736b056e1ac5830ab3d7bbfd30dbe9076ab9af3b88563b426c569acfa000000bf5754aeaf12b914f0ad8a8683e2359f769ab6a818a89e20a80d7599922b9193dd83f8ab76775b761fed6a1d9468b4bb6891eb62b2e9708d0f6f1f7a5b4c821d7ab522e04a4e255b41587a34a9101d0e5583ef8e8cd8bd8aa05880a5e37c364390fcfd7bc814773de87459e62b2a69284ff12709c6931e8686cca97dc3b8864d74845f8b8432bc71d083a97376a590ee983a989739be50252d3110bdad6fabae3fd5a6d03f9a62bb9708d4873728742007506bfc5e199a5300bb4dc2d263016c61d386dd4bbad7e6cbeab8f0d368e4a4bb4a77288eb54cf8bd73b38cffe3a98d0d91fccc85504e628505e69384e37a16e2206ae1ef1be07ddabbc8ece537d2bb11cee6ac63e550a1ca873bb7b7dded06b6e48a4ee642c3ddfb8ccf47e4df82b7e4f709eac4a3de0cebda35fdd63bedd21f9bc023c2b279c84da0de487a740f19fbab5dea99aa6e91c59214cce513eb2b0000000fb6d602ca370f8a5829eb9b28e77c111d1b05de9b3df3c62eae3f3e3d762ec5f82172ea6a25c746480a44dfa5364d21375954032351006e53bc179ab2fe93791168b32a2ba650288ff6e7776f545a5b574acb9558d3d468ab656c61af67327d4951349c3dec54288d527be522c71a1c17040d9ac0b71156b4dfe396e1948b4d2380da3e758b4a0d3833700baf5daff62b61694be1073d4a982b33920e0f9f0000001c89ea21ce5f1184580b5eee2e95024238a71bdd4b1b94b4115f7e14fc940941813abebb293a9a28fdd526815b11e5f606637f9986c685e6495995774e2f0f469b003bbfbf314e65583cd74e4419434dfe3bab8f3126f830c479ade11895a6ad6f7f8567c9bcb5858a6ee4d763609f85cab43cc68039f05d6258810dd663015e9c0155ce2cdb541cd48f16fd6107c60300103800000013ebf537bbc20d513504759c3025661feb28879fb181fdcb75898a45dae77ab6766e116b3faf562b2ec811b6480ce6f43c7f112e33be064ba387c07e72c3ff66232258f7ce4b51553d7fa685d4ce5cd92a49d9135b12dc4445b63cce6c398885242b8a2082d233d27c337d6a367b8d2e52381e9a20257e1210a378193d770a44a00516b60000007e78e77d8ddc710bef61b632721a7a5085274c740e8622f658ff0e387c95369f1bb8cc5dc1c506b3e49d9fb0f992b952a638c398c11c91afa391866698e89e9eff1d9746b7979a2f960e359028739d88c39ec88891e95990857bb39562a658668894c78753a27fb4536fa8fe643c093ce7899f462a9c35e39dba5592d9b79b0d9e93fbeb3fa83dbef269b7128ca9a9f487dba49dc37837744e2b210e2646d6007f7e0000007eb0d32c565b8c4e8339889342909a35988124db1c1614d50f5a2f30613d272d3b1deee114a86f0ba16505a7750236040b7fdd093a1405a63605abd60376820b6a55098f050235b7009571a42f5ea3845da3199aaa5293b12310a7ca83b99cffb7df2ac20ea7c4252cb864c1b79c6da26ef99e74064ea5454d52d04ba8b54a35294984a7465c36398a6842e3232381173a69f1445da30e5d4ebb86bec182dbada17899e6ef8eb1547be968696eba485070451ebd422368600a7a575419441a4e400e7e3b3cae395e213812d724f7b732f937248dc72b1a7127ef6a27570e3b6c80305abf270af42414d320f6e01f44b61db20822aac51f08f61b076419eead2025101cf0ad13b22808bb17224165208a4a090aa1028f281ca66723ba331902d90ba6e40852880ef3bc0df1470cb63b053d1c0132e30000008f2d335ec69c3b5ba73b3da3403ed6388f653784882efaa52d66c3053fd6270ad015ec210f632f012482486cad345a1e01b0cc1c1de11166e60da0df37bfff34f6682ae03f3253c62f2398219b52a4348372ef536e63a76d236656ea936c9557560eb14d5cc44bcfa14fc3b84e55ad4d9f174b26255598774d2b0d46439741eb6941fb91549b87538e5564d0b055ece653c0c24b5c0e41db41a19037b4d878aabde894c49c5f93275663984ac7a815bb9c0233102049743c3b7025c9cd054f9b73fd7a73d96b6d352b9de0dd7205ae6eb70f6b213d6afddc4a4a2d63ee0863b9c944258e398382000000783ddf7bd5402959199d51c390cb471700d48a732295de5f46e019b855dca5280cac54a47e09bb8c179cc363a087a136d612df27096039fda912d4130164ca4b28547aee92330dd531447696286a4549eb228a80d143cd88a14e026bf7990af930f93d526750b0278b2f8e895383122f224b7492dadbc16719dce4b7966337f320079f1ef2898e0fe085f86a02772090d9daf466748281f4f339fc0b1a97d50cccf422eefd117139084ae9b0531ad81c75ca05642581b7e080000002b52c214337186aa7801aa3f01f984753cbca1031ed0715f80398b554e9b6027de88b0067770f3663b98e93eed18671a295644998047993d18f5117c10000007aee7094f0337e8cd86cbd766eb8798b865687a2de7aae28773ef2987ab89461586b7543627aa86783d35a1c3d4698f6333858214c5297615d9400c88189c687098f95312e86b8f16f734f0ed8436f76e155d8dd5707b4747b2f7b948260c5008d8fea8b28bd83a0337c14d3559ebc494b7242763f3342a71f339f971b1c96d624945ce14212f423686f9253a697c1e28e0b9c0000002f8abc56573c4b93648d794980a14774db3271c59797fa523d279e9998a698b918341ecc22d3e098e7db79a8f9640cc75172dc45a1323036692cc4c08f75988349622aeb9e82ef5f79106b223ac16d35e76109ea554b9249cdf35d060d46ffd5702504974f739177788038ae68a36659c02357c7ea4527ac4190c85a06b448e71880a89e720e856df7b9698e48614bf15124b83f8dd72b6c7b982fc4970128947d96924f658f4f9080bcec6db0206378d363d95b61eba351ff2d6ae70b5cf44e4ef7148abab981e155790640702b3a676a4a5eb77d7520f360bcc281c7498d7ef7745ff6561f3097b3c66400f2500d9467399a5a6af94df0f04aade899319898c1c07c034585acd65f31d148ac70974d8472ed3d93fcf768406d5a9e955dd64286ce335e5cce943d02907a3a88408a5a954a468435411877185ea10000007287e4892a2d5e59fb6a465a6956be5d5fde4028f18170917589a85145f58e570e8d2a598211e32b303e34513b3661751f3d0e04c1c62a471a0c30852380610a47807c66bd4609bd43b37a00ec578d0b037c8da66cabe15d4fb84e800e4028f6325d453c5c5c534a0633330c25098304cc5414b9e49086488293447d7dbe9c11ba921aac8664c770ab526ebe28654fa564d7b74aa4cf50bc28289326022e2a00000074ef1c895f4c64bdea7719f9658d916323485f81535dd4714b69075ea1f2539c82553d83538e828113d884eb747e803b95a1b292303688322776b6a0956beb9184a88410c274cb877347837135ca49bab438d7993514f736cd5c467d6543960935271c303f68244c051318041f27e70cd61101b80d0000003b06b020b871263fb11bbe851297c90cb7a132895b2e5d90225b5f41e08233609e201e6c7786cd6e323864911e5ac2ba50d8445014af74b7fb6d2eb9567e2c49141b542602507b2b476caa95b6e88ca5768215227edb1779b7aa6f4cd76643f361bd2765d0535fd56157f8e957c2e549e5104740343681be256a5f24f0b42407f73510542697d43897912f046737132f346efe28ca09230d40189ca646e18f13cde813488c02469d096af20d13b400e3463e245a3f94aa2f116704fc4a0a0abe8b753d81fc9a904464817b0a74d6987320b1653cd65aa00b59e56927eaf14d9dab5817463a9d690999ef8825f9941e725f8acb99c993893aaf6d9ade4593b22ffeef32feb02335580df42137315f45ac9e76bd2a49a7c13d00182fb3532a0c357a0b1969bbcd3e5f5b58751a4600e73b54ab2716898c869f7033ba7096d1890d047e6d326797055ab13c4414f055219f4175cb28bdf80f2cd30e1620052feb000000fa079d418d6407cbe0c78c7bbdd4d5ecb959aa76000000e2522f8a369382435e5f8fda89b55866edb8fa52440e55f5c1ede360db8380a41eb4186101ece89afa5408fc0fb6e5cff28e8d5b9de0b369f78634c5e7c7ebbc6799264788d13dcd4e769e21bb4dfa667b3acdd55b274bf544f8f724c6905902363efbe22c4da8f5533e3ec09eb5aba1697cddb6d2f3635b4a0489429a753edbf1be189df3c13d58ce30e39ad1c0bcaeae4caed74b7890b35eb1f4784b0957d78248b245882de26c903d887ad48084d36ef54988c6b2870c854ee3f243efec1fc75a3451bd211476170baa03755a030d965bf8844cd7984c75ed0d8c570ba5204841d51ceccc038aad626d2b139ac3062b8076aa655b69fe5962215683635585354638bf0a0d5a15068e04384502dff555483b2c222634f9780e07120d353e3e384e1debb74c19694cd1623f95091c955f2fe6923943253877642f190e7b4f426647837b8698762db27b34937432b252539523b18014cea60000005471ad38a5b28b678f6d01438cea53aec14c97c8e185712b9f15e09c2f739b3425985720bb9390ab007d94cc02bf09ecb743ecaf655aa781719fa2187251c54b56c66f42a06d7cf5b7710f92576a8994c46c3d196aba554b8fde501829aac8f570c5644e95665b781691729e8e6d16978fc292f5618fefda6dbfdc4d12a24a0d1b42526e35510812854c195629394d8f2bb4ee15099e17826c255dec20e287091b703365aa11970e1aa29f163cfe1a910810d5970273a700000002f1da013529328f521e9c6d9e6018a79ad4a6bc4c84a7f197ba3d8a729c8a4b8b971a60b3460193ff9088c8c88257aea97602adfe4dac7b89af8110aaf8c58d51138bce4f7ec3845e17b453180162a7ed7d3f4677b9e56bc1965d53657eafd74d6bff703b5f7d66567befb55eeeda45941a639e6c53f9d15278f34bf69e49262448f11762b6b45e9a3447b42b6ca3d9699e516b2115681b8d4a73db476e533fdac63ee9ad26f4ab0c702a2f1d4e3c73b417675b33da1930000e1d0e2729fd4329c6a1071f53066415000000067bf38063254a06ab92d0650d3606207ae05b341008437ac083aace082b4e807059f30638a72053d7c005147a80513ce304329d005328a7047edf30445ffb04b1e38042dd380415a7403a943903a33450222ffe20ad3a1020ad3a173c0f41b2079c22342821d20b072295fdb1a749a71a47dca167c4de170928f16265a8117e0c51134829124da500e1e2d30d0e7000ccf786090c21608d8ca90a48fb506e917605914ce0563f8c015089503ef3261f9f534140275400000008c09e3c88cca4a85d5bab830d77f803dd107d8974b7d794a87b0e0af78b7d9a7675a8374386171c5068786f51cb61bce07846d646ed1ae1857c69b61401940690c64cbae918d33dd461f6d76170a476859bc95216232598562889b14f8224851ab3a613d582fc4ec1cb4135a09e44b87db8126ec04c46178fc9743d18dc271a2f596b286d27d3f3d3ee9b908cce09642b08a4948d3638c1dc7ebd46e49deb117d444845ef5421167d43445e997f116c1a4c45999fa10599df43dbb7570d66ffdc2e9470e0a10ef641c46c1703b8a2c01197ae602c9699807cd0ba01360a4c0243fe61141ac04455b359114fbd7445558db1143134c44d44c3110b8384448bef710f6fa84438501c0000000041d2c3a1055c5d83eac4034346e81e06e64d4021c5adf0e1fa5e39307e1079f13c2a36250e363b36c33b1a772e2cd22dd768636bca5311cf1ff4fc063b7fc7394055175fb9378f6c2eb506cc78390cacff270e9a788d46ce85a2f5d0531ec767cfafe38a5e518a1aeca7b46e471d7122827c0c6f70400000052832837cd799849b948b9bd44373e7183d568900e042bcb7c07ab35116425852ca1c0cffe2d4630f70e44eb6ee1f19b957ce58458634ec5a9d2eb5b2169cdfc19e68ded232cb11586c28af0803c7cf5023d410c5fe679d01af4b052b1ce70533a3d4053348500532ecd80531243e052c86c80528ff89051901d504d40c740427b65f042002ca04080e3c040ef993042692a2040daba403fc2a8203f5b38e03e96b4703e2ca3103d7594003d0f4a9035938bd031668c003fb1e2803e8350903d65fe8035f5723035e23bf031bbc6f031ad7e002d5a3f802dac5f302d9ce290299bb080298ed5e02951d9001ef424601ee9de101ebc59701c12fef01c437ea01c3ce71018883b10185d47901880c880150d83c01530e3b0152c1270121d95a0123d3e001237c0d00fa9b9800f9027800d5069900fa67c300d6638800d6367c00c59220e7ebdc9573f624044d4ece9e39fb1f712e6281b300000000) ((PackedSmallAxisBook1.atIndex 7422 16 16 4 12 0 0 0xd5d39150d5539120d4a490e0d2f59090d2f59040d2f49000d2d38fd0d2448f90d1a48f50b9b98ec0cfb58e70cfb58e20cfc48de0cf448da0ced48d60be098cd07d6b8c20cd548be0ccf48ba0cc838b70cba48b30cb848af0a29a8a50a29a89b0ca148970c9748930a29a8890c8748850c8248810c7a387e0c71487a0c5f58750c6048710c5a486d0c5148690c4448650c4248610c37485d0c3148590c2a38560c2248520c1a384f0c11484b0bc078440bf6583f0bf7483b0bc068350bea48310be2382e0bc168280bd348240bc2581f0bc3481b0a2998120bb3480e09c298050ba448010b6277fa0b6267f40b8d47f00b6267ea0b6657e50b3f77de0b6657d90b6357d40b6447d00b5f47cc0b5547c80b4f47c40b2f67be0b2f57b90b3057b40b3047b00b2847ac0b2137a90b1847a50a2a879d0afc57980afc47940a2a878c0af147880aea47840ae24780071aa7760a92776f0acc476b0a9267650aba47610ab4475d0aad375a0aa047560a9947520a93474e0a8b474a0a8437470a5f67410a5f573c0a3c67360a6637330a5d472f0a54472b0a4457260a4547220a3d471e0a2b571900abc70d0a22470909f4670309f466fd09f466f709f556f209f556ed09f746e909ee46e509e636e2081196d9095a86d109cf46cd09c146c9095a76c209b346be09a656b909a646b5095b76ae095b76a7099046a3095b669d0981469909744695095c5690095c568b095c5686095d3683093e567e094c467a09404676093c46720932466e092b466a06eba660091b465c090b5657090c46530904464f08f2564a06f1a64006eba63608e4463208dd462e08be562908cc462508c6462108bf361e08b6461a08ae361708a346130896560e0896460a088e360706eb95fe088045fa009fb5ef009fb5e4085655df086245db085a45d7085235d4084945d0084135cd06ec95c4083045c0082945bc082345b806ec95af081345ab080845a7080345a307fb35a007f1459c07dd559707e4359407da459007d4458c07c7458807c3458407ba458006ec857807ac457407a44570079c356d07924569078b4565078635620755655c076f5557071275500769454c07633549075a4545075235420748453e073b5539073b453507314531070d652b06ed652506ed651f0715351c070b45180704451406fb451006f4450c06ed350906b6650306b664fd06d444f906b654f4043ba4ea043ba4e006af44dc06a844d8068564d205c084ca068554c5068654c0056394b7057d94ae066b54a905f384a10669449d0651549806514494065144900637548b06375486056d847e03a4a47403a4a46a061e446603a4a45c06133459054984510604344e0549844605ef444205e9443e0549843605db443205d2442e05cb442a05c1442605b4442205b4341f0549741805a24414059944100592440c054a740505834401054a63fb057343f7054b63f1054b63eb054c53e6054c53e1054d43dd03a493d4047783cc047783c4047783bc052243b8051c43b4051533b1047783a904e163a304fd439f04e1539a04ee439604e243920477738b04d64387047873800478737904bb437504b4437104ae436d04786367047963610497435d04795358047a5353047a434f0476434b0413734403a5833c03a5833403a5832c045033290447432503a5831d043643190429431504283312041f430e040f53090410430503a572fe040042fa03a672f303a672ec03e842e803dc42e403a662de03c152d903c152d403c242d003b942cc03ad42c803a842c4039d42c0038a52bb038a42b7026592ae024392a5037052a00370429c0363429802ac82900356428c026182840261827c02d4727502d4726e02d5726702d572600324425c02d57255030b5250030c424c02d5624602fd424202d6623c02d6623602e4423202d7422e02d7322b02cd422702c24223029e621d029e5218029f5213029f420f0297420b0283520602835201028441fd027c41f9027341f501ff71ee01ff71e7024f51e2024f41de024b41da024241d6023b41d2020061cc020061c6022141c2020161bc020151b7020d41b3020541af01fd41ab016181a3015d619d015d6197015841930164818b01e641870164817f01b5617901b5617301b5516e01bf416a015d7163015a715c015671550156714e019b414a015671430182513e0183413a015661340164512f01586129016c3126016431230157411f0158411b012f6115012e4111012f410d012f610701306101012d60fb012d40f7012c50f2012c50ed012d40e9012c40e5012d30e2012e30df010f60d9010f50d4010d50cf010d30cc010e50c7010e40c3010f30c000f750bb00ff40b700f730b400ec40b000eb30ad00e630aa00e620a800cc50a300cc509e00cc509900cc509400cc508f00cc508a00d6408600d0408200cb307f00cc107e00cc107d00c7307a00be407600b7307300af3070003e7069003e7062003b705b004f7054008840500006804800067041006a503c006b403800067031005d402d0055402900365024004540200037401c00364018002d401400253011001c400d0015300a000c400600063003000130000 0x3ed648d2248ff5b624d2440a999877666544003ef79cdef7abdf38c5c1605400a4e728c6307bdcee0cdcabaa9778776ff69636da4408777565444322100a977877765504003c0e070180bfdfafb7d005f6f97bbddeaf57ad6b38c5ed6b56940000e9ba4e8c20f7b80d5298ba9877000655443229998777655040032988765540001312186c36190b85c2a130984c20000083c1e0f06a1f43c0380700143a8750da1b43686d0da1941a8350bbb7a8898765540009887766522433210fb6adc689000eedccb000a9988049687763534332100a368ea368d0028c0028b00000a268aa2688a2287a1a86a1685a140000284a0e83a0a789e278a067f787065511422321098873336445432009be6e32e6d9b66c9b26c9b26c000000026b9aa6ab777a889876554005787665543321110fc01ad91a44999877655543322209ca30841ee700000358ca00098877056544377877655411322108800067651113432fedc99aba98770008337364454322100a9998770006445438877765224332100db56e34480008876654443221110ff5b636924408777655444322110a14000000000369eda6ce9ada54ca56809ca4e746107bdc09c9aba9080700644f3beb9e78e38df6035d34cb38876655541132210ff6dac8d24400000207df6db79d75c71b0007876555242322100841e0038000358c0ac219778706551142232cde6b3398cbe5c0196cae570594ca65327928777655343320010f8fc7e1eff7f9401e5f2fbbd9ecf6fb3cbeb778765544433211083060c07efdf3e7cf5e3c7600000eb9e78e00037db6d71c71d338776544332110000000a6aa689e79e61c79659644a546526bfafab5a83a07b0e1a78402104849e041800a03ec5ed6b02b3a4e4e739f194e510400f031cc6b000a9980007556504446679787654431210999866766500444079787664542322018000007da69e69c75c6db680064d9761ceadeb6aba939462e839ee7358b581400797870161512423a988765543330201ff5b1b6890008556765433222100ededecebeb0000000000e7eae7e8e9e8a82809800d9362d7c1eeed09c9baa9181611d9d7d7d8d7d6d5d5d4d4d4d3d2000000a99844476655430089876445444030219876655542232100f1fc7f1fc7f1fc6f17c5f0400f07c1f13c2f0bc395264478f1a2c58b1000086000008776555422322100e79df8df6db6d80035d34cef77a88987600544038877662524332100db5900691200cbba00097787065588b99a987655400098877654400311218888765543331210ff37646890009218638a28607df00001e75dce79bdeb5900317bd6d5e37db6d75d74cf3cb2031c70db002581a448866765443333321098777644544232108400f038000358c5a94a866766544332001088756534332110008c20f7b5cd000006252a98b98a989000988988981981981987986986982982985984dccba99998765540baec6fbf0beeb6cb2b00002aa69a280009279269659238a271c71f85f81f35e79d75d700d6738bdef6ad694a4c0094620839cf7000c6b16a88676555433221008888765443222100007dac91a449eaf5001d4e7f4f9fcfe9747a3d0e873f9dcd8483838281810000000000807f7f7e7d88575655433221000000dccb111a8898d1b376cdbb356bd5a74e9d19c000dccbaaa8987776009462d83dee735ac5ad4000988770611512429d3664b972a4c990000008f1a3458a02242850e13f82fe03f7e01c3e3787364454302010d33cf2cb2c80030af09f19f08987776004540131feddcbba99978700c67d9ee79bdeb59c6017056d504cd3a4c0d9362d741cf734086214b528e9df6144059440f7bbc06f7ab5ad9c62f78766151142232110bba99987700016155686765443221000898777655400032288775654000232119023f8fa3e000008f63c8f23b8ec000000000239a9877756544423208c200781c00018d6296a9877666544003112988706045401312194610001af6b9a00316b82e0280a02002098260a8260280e0880e0780e0682a0a82e0a8260881e0700206816058120380e0390080047465543228887655400032211ffbbde705bd80000033ab9a99800700565449887776544322210fb6a0409a2409876654441312110feeb63692440a0007978706551147be0f735ab62d400012887706554432211105d6d93ae3408d268f45a1d0e8341a0d068341a0000033f9e9787765544432201fc3f87effe0fbfedfdbfb7f6ff7800000fbbf73ee000fb7f6bed7d9fb2003ebfd8faff5beb7d5fa7f4fea7d3e701bd6b38c62f6b56b587765552423222108676654433312100fb5b6d8d22008667665443222010fffd6b8d8408aad500000a9802a551a8ce270000000289500baa0797870655448a8988765504003287765440032211009b80001369acd6693399cce6530984c661308227662454332210ba999080700464546867665543312110038071a544d1a966787645433320a56930025294a528c20fffeb6489a20098877775650400317876544003112100dcbba0009887705698876655543221009686766454331210cececececece00c0cdc0cccbcbc0c8ca89806765444311219847456541312110fdbd258db4484aa97787765540009a98877600454013df56dc689000c71030c2fbaebadb2caebae582dcf72d8c6358b58060cf9b35dc803265c976f63bd8af5fa898766544433320df69636802005857665433222100ff5b24924602bba900800474565483dee739ac0016a500e97870655441312110a8987666544333209259238a28618617e07c079efbdf3c00003aefadb6e78e37df6000035d34cf2cb2c6fbf0ff37646890008987666544333200876445444403021198776665440031128776554333211000d258d2249240db5d74cf3c80000c6fbf0bc0badb6caebaeaa69a28a009e68373365544321100eef7cdef60d6738bdef6a4290a3e8fa3e8ea368da328ba2e8ba2a89a24000000000288a1e87a1a85a1685a1283a0e82a0a82dcc88b99a98887067cbb78a8987655048e39a59649238c0880821800e300e3e4e3c5e2e1e1dddde0dededfdec0017b5ab4a5272904217c1eb5b1cc6b16052528954aa5529944a24924920024f27934997a1a0042e170b85426110880c1e030682c160304ad6949ca31800007b5ae85787883848382797979008181808079977876554443201005c00b5295a027294630ffeee0dccb777a998876554431121110d5b36c5ef6a8014002729461083dce6b5a04b12bd4d4d3d2d1d1000000cfd0cfcececdcca5694a5294a52930029200290a46900028fa368da3a8d0028ca1e87a2e87a228aa2289a22870028699baa908070064459fa7c9f67c9ee7b9ee7a00000000009e6789e277ffeb64818448c90000c8000000c6c7c6c4c5c4c4c2c3fb6a040d224000bab9b9b8b7b7b7b6b5b5b4b4b4b2b3cbaaa98877776005aa67978764543320a0a1a0a0a0a0009f9e9e9d9999999c9a8987655400032211997876222544332087665443333321109998776665440032feeddc99baa97870035b2268920001ab4e9cfa33e7cd76ee5bb77263a988876655543002aa98776665004032988777363544320093224478d1a2c5871218000000419873336445431210e78df7db6db6000d72cb4cf39787666522343201a000000279a69649248e289b6db85f7e07de75d71c71b019ce2f6b5ab4a000074dd2746107bdc06358a5a9418070064454322111d4ea34fa6d280349a3d1e8b43a1d0e81a6d3cc0000cbcacac9c5c5c5c7c8c7c6c6c500c4c3c3b9c0b9b9c2c1c1c0c0b9bfbebebdbdbabcbabbbabab900b7b8b7b6b277a99887655400037787665443222100006b64691240008a9b9b9d9c9c9b9a99999898989796b2b00002aa69a280009e49269985756554332210e6f7bd8359ce2f7bd2d48776554413121110bb9a997870004645dfbb66cdbb366bd7a8069cf9f3e88857565541132210bb740000002ddcb76acd9b362bd7ad5ab55a9529d3a5468d0a142800cbba999877000655bba99888756540009778765440032211db6d80d35d33cb2cb1c30befbadb2caabaaaa400280000278873336554432001f777be6f7b06af7ce317ad2939ce5084600781c000dccabaa8987775a988575655543210c58b0ddbb76f60bd7ef5db772d80c86e6ec7c6c6c5c56e6ec4c3c3c2000000c1bfbfc0bf00beb9b9bdb9bcbbbbbabab90000b8b7b7b6acacacb5b3b3b4b33d2df2adc6888876664543332001a29fa19fa09f9f9f9f009e9b9b9d9c9ca988777600544031efedd9c9aba9877026fbac6d2448337873644543020183c00700006b18b084289787061151433221d7ab500d1a7466cf9b364cb931e38766151143322110b3640580002bd5ab5aa80a552953a5428d09f3e780013a6cd992e5cb6867664540031121ccaba91998007005f3bdf7eb9e78e37db6035cb2c6717adab4a52539440003e0f738006358759cea88776454003221109867615114223210bbaa9778777655045587766543322100aaaaaa98876550409dab5a527200230801eeedd00cbba999181793498012b0049e4f2a944a2532893c9a4b24a2d140144a25128742a14ea753aa0d02813f8c630739ee7340c0296a0988770161512423feddd9c9baa98007b7b7bdbcbc00bbbbbbb9bab9b8b8b8b7cbba999800700655f6f6f7f9f7f8f7f6f5f5f4f3f300f20000eff1eff0ef00edeeedececebeaeae9eddbb00ea03a73e603970e1c7800ddbf76ad5b75ebd9af500000006900033e6cc032e4c98f180c572e61c182e5fbd7aeddb802d5bb566c5898776665443320019f3e7809d366cc972e5b694da4b603a4e8ba1083dee0354abaa9877000655443e79e38e37d80d72cb3d33cb177877633454321109e79e69659238e38a184000081f7db6de71c75c6c001a659a666988776454003eefeddcbba999800e06b498934409876004540322110a9984447556544309259a592300088002171c81cffbddef000deb59c6317ad694a42709463003c0e000dccb777a99887dedcc9b9a9998760a6718a5ed6ad693948110020e73dc0034e762d67898776533432110088765540003112108773364454331210e7cf9f2000388001c376edfbb6ecd9af5eb0000000d5a74e8cf9f3e6ad40005273946317c1eeee0dccabaa9887778a89875565554300aba987700065511499a9876554333020f3bef8eb8e78dc0036000000035d34cf2cb2c70c2fbefb6ecb7778a8987760059248238a286181f75d79d70006c0000357be718bdab5222877665334332098733365544302018766555554322100979b97979a9898999897021c020005051810001041868018041861800401861a0020820060804104bb0ccb00cb0000cc0000939292009190908f8f0000888e88baa69778765440038383848382820000817e7e807f7f7e51b00ac002aa699289249e69a59640238a25e15d77e07de797e779bde759c631705a73aba9877666544002cb931e3c58b061c164059b376fddc382e5ebf7800009742040802e5cbe3aedebb72ddbb602d00b200058af5eb55ab56a53a74a95201468500a00797870565441911a3c68d1400158b21c486b2140a56809ca4e73e2f83dc09c9baa9877000655baec70c2fbeeb6c02aaea58f4236006808cdad8bdec220800001482181e7de79d71cffeb64691248ffac93ae344000c99c9002a2aba28007005651124232aa9a289e796696428a28008000b4002220323430a1330100313330110430c104108208028a8ca8628097dc70071c75e74108174214514581f21e20c00c202041008c1c1c41121c884fb18e7798de73ace00905ed6052b49cc0094630777cecdc7808c8b9aba9801113771121004249a492455200228a069c8a182086081f79d75b71b6800001906000b5ed5a5283294a5b084000aa2052736c66dbb236c0080118400d7b5cd0314aba97787705113221a4921c84b251ce2f6a56934a5328c4111282766253343210fc36f4963401ba9988888676050034c241041651b6589a49249080010000d6b40c8320ce738c8339ce739ce739c8318c6300c02c006318c6318c6000b8001058360d816b5ad6084210d816b5ad6b5ac1b58210842108436002b4a99686766454003287766454003221100040c0002249fbffbfffdb6db591a4409877666544332110ffdd636d0040fb5b1b492440dfc37efddb76ecd9b35ead5a7480d0033800003365cb931e3c78b0e1c78f1dfc57c05fc187002c17efdf960254a93224488f1a3458b162429a98776666050343826884848383827f817f807f7e7d7d000000000f7f3df9f5e7cf7f1dfb76945ef83dcd6800002d8b9000686760151413d1a33e7cd9720001771ddc38b0dd79787650040311218847465541312110f7800ef39bd8000beaf8a986765552423201e00001d1bcb18a8992686765443332108772622533432010ff5b248d22008776665004032211ffbce58d12008667654433332110d64003489000b6db6c6d2200) j))) i,((fun j : Nat => (PackedSmallAxisBook1.atIndex 3628 64 17 5 27 0 0 0xfa0b3a376880646e4f5bb0e029c8a59cd6e013921db6ea980e823deb54e40725436baa3e02d98fcbd50503013a7be67601196de07534808d730ad8974034a6185cca101591026e64400d772d5331bc04aade9db8a8054c3879d43a02606b866a10012de6d53102007992a5587e003cbfb51c3d801e6eb4be1e000b75c76f2e9c053ce31b971c025dda5cbb77012a6bbfe5af00d4a6bd6ed1c05c65d7b865e023a9705db1400fc04c5e97d00ab3033b6b7c05618041958c026f0de9daab01c801fd6549008f97dd729e403ddc1d1b4bc0484b3fbca4501baf8e7651600be28c9f284c057898bb83f60283c701b9e400f004a560e60075e3cfb66c403ce19f5b32c028b8d89d17c00ec03816cb080d64a2e725200522ca858260019cd927d91500b00774ec7d005668e07637c03a9d9b3b188024ff085d8a901250afdec47004bbdc7381c80270b5fbc0ac06391708e839030dc95e680f800000003e0000 0xf4d05cddc0000bc080557589d33e1d39d3bf8379f72d8296db108cd6f5083b0f41033f1c87e66d525c9cdb92b8141ff5819b8e9e9c27d1753898dd34bf26c915e426e35c6d89678ae406b0feff1618ed654a1cdaa7ed949ce96ed26145a37c1ffb7160a7796bddd85d7528d731c8d5e4bdd0847350d48ab4f561764e921e0fed84d5ccb05c8ff7096de540f4fc98154f6100000001e5fc303980c50556d2888cc3f71185e821d23cf4376fa30893e360bc4c2a12ee90b67a5a36d7857cda969cfb061bff68b5cb6ce44e5c662edf8b261ab02a21de026efbbfe8053abcdcef4eef4b5fc30c9d5d6d3dab4dbd755a615df93f13bebf5257c9a13af77bb66a83992d500e47a9fcedb5fb1796a73e12bd67b937a0318ef2173cde0d55dba7a312c4925c99370872ed38fc5d793e48b8886c65443e0c176f318e9d2e2ffa9dc5be4d908e86e30ef663e2fdff085ef3a08b458b10dac6b61b43964355d8585b80b00adf0f80ed97ec0000000c282b99e71794d202fdaed326ce7627595545a9ff616931d4543a9cca281a050c5e6e7ae002a8bc54a294c8d0b09ea85e7a3414f3e9fb6a9502ae367bc1153bd3f39c8a1f4efdc9276f50d39178c9be9ea290360d3eefde6b2dc1343c3e99a48a499b4b23ff87f1d48490a496dc6c3ec03118950b0f7a09dfbcc48ae928952674114be1ed5614e128886d166633b10d99919c902746862c25448090b1e70be4df8a5e5961c3003a39243459117ef328e17144353cca00ec78b5968657e0e61723970a0e34c4ea4800000000f8cfe00cd3dfc0f458182197ef0e6e4e00a7223c0bf32500000002db3c54606dbeca470ff9c3bed8395e96859fec649fe41f2abf56458064baa6a99ed35d17e23562e4479b47110c9dd9846a5fce01d4ca1d518b1892db96f3efa9d93fe750f775c9bc8f992b120a254b47b3fceee6733f820d185d7a36eccb45ce6ee892e1a90b8baf1c30e6e332a9b5354b8e6278b8dafa331754f1438a98bdd93f65842776fd249c837a90b741d273d082e7919f5b9a0e8b34241e179a574199c207c1e34af7bbf29f397c2bcdd1fa78bdd10b03d32d3524a9b2197a77e81829eb34e948525110fe61c6a0c66d95fe0d4f92241aa439068d1d55918bad3bc9174e735cd32d18d8b3ba6924cbb94c1c20f28e2a4a7ba4b59da570e8a69e789e71960e72b8848bc2e0798ef6bf81517965945ae6dc200f4b540c0c40a84141225a84d47f85f4b0825096d5be2474cb89195bf1f9de44689f170fa638c085a3200000004a02340c4a9c819ac165f843e97a57124c7afc90419aa58dc0ed6026ca3f0dc6cf9c95d3e36c606878b717eb5f4564fce0be9202745f209cfd50a69c14f99fd85263e696951fda250f5e7a334ae635abba8c455c63946648f2623e2e04e28b6165a2600ec42dd8a109e27b41ff598cfd1ed33897a8c7f5242e56eac46f3f214ec16c3a0cd60b3d7fc0000002f85088cac5b331f9460cbd5c132f9cb4c849c13377a5cce6109331c274d8941b35ce96cd57fa033022d4d9007637142b0db1f7b3926a54e590de3801ddce5c358396ebe0e58a933944b1ce7fb96391f738d76bf12f4381a5bc2c7997e3acd40c918a2fe4215a0827ece346736f989b76516371570435fb650c45ea358323295cd0ea19e65e7801b799a851e485b64bc81c12dec1e376054b9cabc5971c549599261468e28399729ac5d3d27c81e98b2050ea48ae796236897c912b6623446a48128801e3912449b4dc101b7b43807f90b1b5c420a66b06ae7f8974a932709190992cce2660c1c9a859025ebbb496cc54254602c93b25c24b93d40e9ee400ab540f0d2973a493d8d2ef892fd9fe1730d253247e40bc5745290890888bce11cfbd50b5226f1e00f716e71f65a9ab4569680d46453b942be1749842d51093924dc75251467a93cbf1f8a80c712968074a01dda16a0470000000f13807fda39a361d3fb331123175d2c8919bce477a792bb2e313f0eded639716543beaf2fb510c0f24db601277b7f5b519c39d4b45ae3443f53cd97a72bb0177394cc4b43358d71e2439fca05d0c90d9a108410d7c5d2ad6385d1112a7189d7f606ade07300eead30fc50905570496e6823445aefceb1e7b13664753d3204854507a3738914d13f0c5a6563c833cc056b11d5a5c8651ea31bf716c5aa785252213e7949802f260d1362b97be8ffdb306830e822a30604820c9abec78be8eaa4cecd71bead91f8e80ce2f64a000000642f9b97b437558a3ef548243e52eef89341853629a3b976f10658974057caac558e637549287447808b9f020668127e85fa1c6b7910599d8372f72be2d1bc869285e4a3208f30a7d9a4cde2fd13734f3b9b765ad6b644f90afdc6421aea5a8a138698757928caf764e58859008ee5e8d9a560d6b0519cd752b6fd941a16bc7f7e4319034a4492d2f0ceb538317da00bc54801861a92b86b40af1f56111c45ca31ec527230348ce116057bc20df3ced3abb870dc29e23dc8e64fc6d323a76c24d321f10000000c38dbd2ebcee0cab6b1affde87ea98f6b2d368c438cb76970886fa57203fdffcdcee6de97cafb4d782e7f9c7c86644bc15c9f7339fdf1123601187a723906cc22edbf0f587d54b439411e9729f14415ceed4c03fa0492880000005e515f650968624aa359432b66e8af5653026872ed6817de6851fc67b94966d4ca65590f63bfd753539efa24a94ee45648a6c3f920cf2d2b671f3dcbf1f959ecd00ee8e54afec7b8f8527080ef3ebe81c6b13fa3a01e94def700e18ff4cf12a2e8c6cbd72decc4a946b2d7d6df137ce131736c369cb3419498a15eca63925d70d19f090b194ec797a09dddec25ecb2efd296e39b6a66f89cd854623f197b1bcc5a8d95d122c080cd6b1dc47ce5949e7e39f354ecb7af3842b4b31c299c8d7755c55aa1e50895f1f33630b0a4f854a1e48bf45b21b91d07ae28d404f8e282bf10e8fce872e19827870413b0470499830340c00117e5008814679cb863b032f1c8cef2307ac10f2d7c084cf022802310ed8b484566040896c5f605069842520a5ea605245d00eba6c0ead7f058c6482b0698045cda0000005154ec2aaf70d40125ea91c954f7faaa6e4221274a5e7dc75c3611be94d5474bb7fa8695f622e541d9143c7914d904713845373d7513aa3cc96348c3f387e1d900e8bf74386c40582be43a1468e583302b000000038610e15eb5a8da39206a079c29380f118a639ff6794a3956e8675b2347e201c8a940acd32476a3e930286f1adf5d8d4e4206406c927633892babd10c7c427cd8b33224d313b7cd4a4d8b04b8b7a241ff39092c6c6d2a2820aec814433e89585b0368baf7f9872b6729858e92668014bf521fb3526966245e1091c8e268d945e4ea04e27154dd34dadc8b27a643b8e3c1d9fd157796ea3a61682548732ba5856019e68b8dc9835f3340e4ccd316a3a8ad532499c36a127985907844b662c6477adda5937a92be1f4950ba2476642a26e13917592696e2904fb500a588371a95452fa91ff75ff28aa32015a7b72add208d45dceb3f2efe573535e923b1e7794ae38d7c8111468a848a342aa9788ec249464f7306a1e6727f6cf86d2f302cfe44743c29117567074761c2afcce053bef0000001fd8fc4c9513e5ebb582ea2fee5c7e7f8b78fa4148a6e130abeb0609f054c1e5fe1496e8e21d68384050d8c7f72e917ffc312e157526247b4cb54a601244b892ae28883fe91b8bdb23b1349a8021965d85ab72709a51130ff7a661bf1afa3b5256867fbf68abedd210911a8294787c6bdc958cbe88a1a360e239917d85db7ec0a0211a0e5ef9e16cf4500000005130925a41c213469652e8574e3d7320cfa06552f4b7e6d29ca221d33b2a3aea93a1614be2ab23809527844aa8331374ab1f568d7c8f55c1524acf85e753d7b3684ce9fd64b86da31874d5388e12adeac25396fb784271360e813e87a854e1687d78b1b27e339da2897ad3a458e478fef296999801a6fa7d28bd4efa249b563a0b869aecca25530f7901de5e7207479bf948e628af5a24e8427df61f9ec803a8720499edf76a78c1118c730e605f03880f2c59bbd76071cb371c162db744a225faf490732296ddad2097581d3ddd3b557cc6b5dfccfcb7a1ed81d103366d8d110104f5706f42cc0cde4503d905c1d9c7d03b5e3c000000015e8dc17deb2011abb004b04705b8549a2a6496bc6f6da945e36fdac5db3964969cdcf9d5790372ad981e4ab33a0b14fe5bb58b9185fbe26f3e187c458e1768a2893a64e0f473c85dd3b20bc2ee7f7e9ddeee16e77cf4a5cdeb2b2bfef5cb8043628c506087e40000e442402d73200e79dc02b2a5026a4400888e100548180ca58e02a2980071ffd01528300332650036fa803f59500b8cd8019091016fa30697c1b013a6f03b58fb1569f4c5d85e717f389853f2f10d3cc980000001450bcc7b8a9d1c3bea0698a8e187e19052db25150fac44d94f8191071c70662f169cb2c4234441fbe7887fe5bc1b80bfc81f6b31fdec746f4c521ec2c78718b7388214484fd6b81fb53703d425e23d20791d0075f91241b37173b590ea8f8372233562a562c19d154d6d64e7b4d437a8237a2b72f4471210139180e14139e5c23b4002020f13e48d02f55902b8b480d549a1791333563d06a289843eede19dbb907662780c7c37694d16ea4966346735a5a954cdd0043bdc140e9f737c36c2a3d3620adba15d9e856455948e8126045c55c995d529b0245110d8678907e22a871e48668c1825e854450d29d3a74d7077b4106299c05cf8c03f5df0205b9000000e3374fdfd887966d747fb4ef7ce9557f417d8e79808bf908821909e90bdee6dd2fe4bac9e2855ca2c7e4ab52469fd217aa0ba09c71739375389032c187f22b8313ac778973dc6e24d91a07d5bab4d230bae3ac93cebd8acb6048c7a3f8c3f4b88033407cb48177dfa975020cdffa9cc7f978947fc391122b8d3a0483055a81cd6580c3467cd3d57b33697f296479b21875902f73618255c1971735370236bd27b3246089c31eca5e11c1ec4e5e5e1c1a346a439f5d30d251bf38072ad800000066765e70da916832395e9f4c5fd75673c8d95cd065043b3f055df600000054ac89531e1b39960a30bde673cf6a2f31db2e05d8237e604581494d2999431f4762871957db693c2e876f11516e144370b9bb6aaaee6c0a0667a6615b897b6fee96673444646dd55fbeb753c8774ef1c520d8edf03470ed5734ea44f2e700428f117e9c3d826a398f67672465a03f5a3153558efb6726bc52c9ad51827643679249e38b47a77a45ddd94f956b44513a424cbb4138ad4672f642a97242e3073dc55339d2f83508a206e2bc1edf5335836130d836271b2c05b8f6339c3304020b10d0911d8ba30c597f36d0af19bcb0114a7717f1de224bf1165e792cd65e3453a727b95b1d39d5275e8910974b0fe7870000008f136d89b7bcee1dfc8384f6e269a8d9555d62b0842ff78b3dc4ba32718c5616a8595ffb449bc82ab19774cb2d8c6f32680d7f48871413333a326ea7a74782a37c467f9d4f70c9874e015a070562064ff4def77ed4dac6c75f68c4cb71417d32281e70dea13db176607fe18b5edea3a02638454893df0c913d487d7e4caa67536217866ff1dd13b0e84ab76fa8e1772f911ad67e1ce0d35ec29839ead308f01cfd7706d6b2ccbf192c240ec5eff748a4a3a3ad71cac9b0e573aa70cc0cb947d21babd94e0ec6d6fcc7936da7fd8daf8293217a3b911e0ddb05864a35c26cdc712b9e42373c4d850592c03afe61dc4029537f0cf0d401e7dbd04acf804f8a981f82601cd72c08aa3083318340bda5202c35803be8a00f41c819df5c08f3f600379a80000001511c007308202b68900d68b809ca961926b01f71a795d1b9caa1f1454a8352071621028279f6ca4cfa587b7b2054bd0208e37262d17156b8b0aa444a358a2339db0de5958681ec421e44de8c334f2078240b748a5906f9196420b0ad014ed4ac205f729db5ef6a62c1b44b3c1201ed00fdf8067e65973e9cb51cb1d10d5998a62fe222c520e95ca360a059ae46dc5029dab2945f88ca9e1e44b4766212ef99ea8e1ce0749e6a9a4e31457a95f170cc1d324579725217662158aa689b8fde4c322723157c0f8a3247c4c103e17e916f62a841457000000023fdafaab3612cd941f3dedef8b23ba263b09c305127409bdcdd27b0981a7d0f9b4f0f36746deb40d95bf8396267ed0893c7b6fd6b2d02cb4f4a7038b1857f2536e7bb010ff08412d9bc03be3117ddde7ee3bcea49ecded6236f892c53055bf7e2efeff8d689c457c446cd0aaed8c2fc3eef067ac9c1df9219d61c07dd679728457fc384dc955138eb3ccddc86000001f6e4f3cd199766aa4fd482be1442bbc685f626bdf08337cbaef39075b70961de5df85ad8a43535d9ef80d23ca7699d5ae44e160b27cb80338587f9e1baf0e87fd086fa684110289dd01f4dfdcb666c7721f3ac3194ef18ae4480376e411c1a9f0cfcee454220a4e30591a11f3111f4ec8fbcfa40e0a11368d209a3a34387656263a06093530082eb6c47186a0e034c0cf09105958e824ae0e23bc5411f1f38000002d6bcb354ece7aa6c04cf4671678fc5f26e40092863ec26f68a00d28d0073677e79114484bcdfd7cb95087039e2decceb7d5a47e24f6a48789cb39ec7eae46d63391698fabb3c8e6d711e12a5efe90f2792a4423d40d206385075ca69eb0ad673e78cddf2e43a2c105efee4b65f9923473979fd333fa53d683d7b5a82f2c964e16affa49a0f40b08c22a346b03c6a64cdd57d659d4efc38c77c712ac4743e216440260093c1d6bc3099d4bee2576280c5bff0e65b2b8bdc54a469c0486c034a363087ae65e73527b35957114c2549537ea0076b31787b15896afb40ba3d073e019a2007238062c3e02f19d80d6cf98e4ca3d56399f9a03118d4288000000a6592f72f0fb5e7395e67adc6d46cbdb61a8e3e75a02687de87e9e52eebbe3178875403bdecdd9ced3a98754d78516b751ccd72bdc96f4dbc6e78fb6e4d6d6179562d72de264b5042e1606a8a1a3fa0192406311e4c4b1808800ff31309dafc0809d8048f926ad58a67e4ee59775d5474fb3d4f7c49acd8351adf6d4cef62b6ef6050153978324ede58327d680000006345636088a55f768f4825a065171c17b6fc1003e458b674694c6950a4a636b4070d05616792f64f691c2cb4e53de2022ff0f02ca15329afac6e1f4620ee2363a83ce4734dc40e4211a18206582a247804c412d089450b0e911861b4134441317b8685b0a09664c824a058c488a3087fee4b0ff14f018bb29430eb1283f39260f7ed0a18691901e12a703afbb407136b80d48780150131032eea80542d3003661dc4f9fb787f0bd311cac861cf4ed43cc4340a58ec20daa09221f53604d80c78827cba0d1d4f41a2c6d02bfd6683781de07e3db606756681f217f828ff82008460c10cc5cc1507558287b9b0290b900969cb000000068e39acd0d4ffd0cc284613896bc23f24e4958c028bcf62ccf53c919ca7967a773addd143e759abf5d87c2d7566b95cf0ae573496fdcc7aa04c416b52fe9be4c12289d4b3e374dddb1d1ad1e745575dcb462a4c37b712ec6e74b58ebd2c00894a5e8212dd4454b523952b31b04a2cb0d2d5a734ae27b92d78cc4af0ffd2997e74a1cb4d21bea13d96bc4efe3043a4cd38e2528137c4c54d81929344c8a4ca512f332bc84c3918c2c64764b0343712f9a9dcca3494a7b7ad28064a47215851aacf331ed4fcc2c2f82f762b0bcf2542e409a881e4e713f021c30825206a06cd208c4a0c01aa02a12d300000028218c1399944874672c4e8ac161c9dfb03910ce0709166062befb1fc3940408a06480228b5080368210d75a4188d307cfab10efbc659e1ac4639d713472aefb46f162d8dd963219ea830355f85469b70b8d8fb1b1b06dd235216cc6716638ce1136199c1b832685e8000000590860dae1b6ad5932772a57d6c557f62da786b1b4192c7276761dce7a55a5f7e29eb9a7b9569a3d52d966e15a042baaffc21d5e158a2c48454577577caa085e55a7898a9dca515512718a6472d95ff3dd2ce35775659604a3e45d10b9be020db5d24e8d5f28327c1143e4d31b08605fe095e7e75ee3a81587cd0915e73874728f4d7093abff78b34faa5a47cbea37e1337159728db29589f52b2439961f1c2e5d8f863a3708f0aafa79e55441af6f23ff3390609893424c484577cb7f5303d7e981410ebe022a5c7fdb8aa0d404d41b6258b0012e1fe88fe978363a4616479f0a0c8a8115a84041bde0000000f5499079774042a9b4205bf20fd1b5064420df9f202d701631caf912336975a50d707646bd7123bc337cc4d5186ec9dd3954a580520a63bc6fe7e6322b9418b9538b58a5c495948327de000c3736011302c0e082b80179fb09bfe721352a4c2407130000000b46b0bf658d52ad0b65edbc8a7ebb89d4f6c292eeca21d7d474ff4b0fd4f76152e3e96d11552863659b58cbcda0f8fd98f5ae3315eb46be95facf9d9e19d7b6eb310fbe6b2c9f6d2feb9da0748fb506b5f68e5e4acedfa359859142399cca46b4c788e9e42921701924b5fe147e00fcc58ebb98a16abb1dc60464b2cdccbfab798bcebfb0bded861c51f0c4b2d3d82a7c6316022b60b62f4c11392d821e76b24cccc642787ac49c43996799f283ab0048c9b088cbad55180a1c22db067853f6cc20cf322119eabe9e8687dd1e4357b7215fe0f0fc1038845ac42d34ea10d0deb9531d59c7f32b7f27d2b483691206216368da294a01338a9e9e06fb567ffe2c25eed4971808efa177737cb350a26dcb5fd8cac7cf64dd1bbbb54418ae7f6fcf39280db18bdd7011e3d404c7e447629e73b868755bd0128ce79db73cc87ba79461a3a902cad5806d7b03334029d8482d0f99b7a5817d7a98baa451202e17a41d097768896aacc2450d40000001156cd88fcd5441687a1d4b7f0fcd130721a483293c40d8fd6a746e1d5ba376a9599f4b650aa51560d208302907d877337d8a86a1151666e289ea3b41c2089f36d34f646fa77a16b2a8eb3945e074da855259c01721e5b89dc8ad4ad3ace765fd5388c609bfb1dc9980423aa40b1a48ba8de97046b80263351b50e6caf828eddb844705ac2f2a7d0adc38c3b69c1abd4dfb3924076d445f2d221c07d0e4148881b29c3e0e349ab1898c75b2e7910ae378c389aef10cb61dd4559dcd2b95dd9394cb48164703d6cc11bf4c292f5a0c8d8d1c45dc4b0a1ebe84000c0062e0e0000000825dbc0dc4344a68624155e977297af885527a70a654d914ab93828b0452511d75ca04bc593fe9242773e864ea589c7806319300dfe244ce363d2881473eae40e138cf1bf68642417fb457a8160aaf28c0b6acc80fb78dc17dd9302b8df404adfa000000031d43b462e49d9cb48f3959dfb96b2c700c1174ba821c2d5026e835ffef43c091c2a8170b6b026f2a202855d3ff8edd7d80130f8bc151f61498bf76e577c6d710fb9ea2df61075bfa8a0d7f8ab10faf7dc1f300263de62f0705d476ebe89f1d694c2ba57cbb7715836e757f71bf6e763d4b43499faef4f1ddae630c6325df3091cad53759b628f8c05450d3a98b360c6ca56a7db789365c00a2e7da4944bbe78d2bd46b1ee9815c9493f6dd7e8da81138f4074f5602d150c0e71780321d2017c1c025f8586d29b80c1b0f1d71e49005df46cf63206e0540000001681f1cb221a05aba0d2bf94a1383c9c6c8cc03284f5002c708b894e84274f422a0190bae4c84e32e01ef7bc127fb41cd69d88569b438962e0d410f0459c603897b84b88aa1cb4e40bc5f900615a033bbe417acdb0583edae0ef6d4fd2702f9b33c94f1454441cf953ec18e7f69a7d9c0c409cca1ddd910df4b984fd83c33e60e17802306e0878364fcc189b1db5216303f70b812f84355c3b595f6a4c508981c63740a6c1bc4c3870267b27102ea008a83f855706e224a8a1662fb89d91fc6a18fe23d14c10505d07ca9a819d636145296088dfe060d3b42d2e280fb20e04228085bc3842233ee10f45d08a47b82def0004ffb41e1ad808f7fb82d5fa03265c80c91ce02d93b016659033500e123c240556df800000001711cfac1ac7ecc81bf61fe60747f6fee296bde4daddbdafee01707764648b9eeda5b79372bbeeb8c6e35a58a3332b78da55b07d6aa4a5455379129baadd2b662a8c7ab5451b971fe5a911669d08902f53f3cc6d9a40a6d0582b6338aeb0e68255f4622f8a2237d58a5c347aedbd2ebf0729178613b1b70f51549576ed8a5f78003acb9a7ca581e64b13c46389a9c1af944a5c38e52ef0dad643dd0c539f3607884e88b4827d6fb43ea6ab1e70f40ef7ff0736c2d0d2458860b5c0142a2409f15504459602625a801752c08ed25040f2681c7aa000000077be91b11a095cc1eb53238d51a07b4fe26c4681693bf2cb4128b94253ea4111c63f8f2bb4aae4aad6d1b3b2b4a9e190a78f949c13239acdb8989efd8d8188844d507c4e2671e13473dab5b8baee9adadcaa727eb789dfb46bc4a76dfda92a94b29216a37e57b91efbb4086a9de9959804bb702e8737501016e89f1d7ee217eae3121a6912ec710d370707685a159217147c010a21730f84590190f5018c4300000025050f09f3b501900d0e2c7f1546170aeb58270e021b2ca410fc5808c97f08b99275da89a926eb484e3debd73a2670b18c062290196c2014cb0847659d8a6c0484d20917a9cf36d6e2f203a15b9d15b55cc153f2ba77d33edaad9d872e987e3eb04a845863daa00c4d3af215d540ab841fc3af2202ba71d608cda78d5e604e086aa3b104a388e079228e61c535f08c4cec8f07931289d49cf141416eca2d307624f16b2a2f5435e4359d5a5cdce8e0f9c19fe6f2e23fb5067265d488c00000052e2b33a6ca43358500fbf18d4c51093a2df5599898e82085feceeaf1bd95c4b64274a84de0c51801d802c8c3bb58d3ddf0cc1202c46b49c38535ba19b2b2f67cac3da3abff8aa69618a288d57ec4fa57f12e517a3487c03a5bff7556869e7c580265c30462ab276cddde81bbef5a612155c81da0c0d998aa278bf6cd8a94a68700777284136ce0949298538d3ae59debd395bcac81a8f26391ee507b0e2ed8df449f9837d362468a8f4cbf1338fbd1274c562326b622bf852182a7179cab09888a0000004e04e53318d44630b94895754ba2f24016b0292b2e04b691c0647a5c035d7f001669900b429e000000275715ecabd47e61ace727940994f0f2b79d9f5c93a9a8d87378eb8e526d1955a2aa28cf74a51012b4a1498a93f806d27eadb248228948efb70136997c27d7a2a4ac44f48d903f918235122a1b9a352ba0c67f4550cb413d0357c3a536847ca2a609949bb902a55a5e5482e10a49ae39449073285d4b04d170ec98fdd592f907b25a371c4475cb816c8241322c2c2553b761a24df56f9ac82db34315adaccab494928ef4a231a1c7be342abaa45c0c14892306da2472c885133f1007de6136f6ec1b355f81a21090153e11feb30a3f667858032658fb7fe9db8321facbff73388fe546fdcc7ce085891bcab1837243809c9c895598982aa50792543ff16a7d81693a49b69d08e2a367bcfa6ccc2e8a5038393b174a261f3964b772d48929a09125128218642a43075d483b16a10be4771f78c6c3ebb2a0d8626193b67e7272ddc64dd5038b6d57295b8a2626761be4c7f1808ddfd69015fce1d280aa2b3cb8419028c000000078f51a70654a9208e4a74289cb5861542f086b071e3b4ae5adedbeb3f68ab2a9c1761b6ad6c2661f2830bd0ce73de997a1f2dac82d9487ce7e1f8561c806eefe1e855887fed9a44b43293b5f5ae443b5877d356178da77dbf705f5e0ec7cd5539f0f2677b9e5d5e0b64d48f758d1d504f4723de50fbd313d584c0f437903c0bb18e4ee02316367ca9fbe526aa7749a132c24a2fcc9545af346767cc3c234367c8e4cd88d53260ec4be7dc423f586875af921d057286980b51ec31947b121e1b8d72c5d8c1123ce5548c5d1a1f59aa471f6a615b5ee056cf19158fc5443ed3e10beff041e1861027dbc3f4de415542243de2600e2740c3c68f70caee8404317006ff0640000001600926220f3a0452cfd8af4fad15650f629c422c39c648872c8540deea801770414246c3283779fc0669480096685010ceeb029b9ce052b6900cc794811bb360216541009eb5a000000004ef1800f0706001a6d76b39df25e7813c5ba5c68981e63118c162250517c444a8687c206d0d92c3a12e93242f7d138804d4d008cb71ff29bdbdd193573059d0c26041dfe342db589a8662ff9def862b55eaf02c3c4ec9b780ae08e51f5a5b69c10b07cece603bf66c016c397f67a22fd268c5f6f12ebe6c1a57bfcc6af63e875c6e722b9783054c29daa7e32747c5adad8e45eebcc8d361a5bbade59ad531f72a41ffb4dbc9ab47f26da0fc1ebd46c9834044a3aa394545348e2ad20578bbf2970640833a98354d641a28c60c659704ecd78a199c64eb2872648608640b98298d6416c1e709598d966cf74a007f04cf70322d4738db415c7505aa2b7aa2129d948843238237b441e97250e6e8e83c5dc096bb9c1fff53245c6385a71b01e4fbe12e87423f59d15ecc3888bb783f9bf80ddb7c05e36bc000000432e8905ff7b8161d3c07adbc062dfa02243691aa6688ab2d0144a35d8a0ced4c366d109eec7236fb22abdb7afb5b53191ae7c7ab9b63c9d696386e7e579a9b67682db758c1883d30180aa5b7aa11f74c36c6aa42e69310861fa766e3e3a73e2e06acf5472df6e677e1e72aad1714030712c3264dd48572d79bb706db8293ba0ac13bbce5bb801e5b4425794ed78937b1791ab0590d6908ea3fa8b177abb55d6bb4c4fb4dceeb18100c6a461c13a7c9384db8f66cf8f181083fa8583fa4273235855aceb4e3c2421b4cb11bd750fba4c0a5cfb0d6608051bc400000027f0db84cc3f5ca0a66792b03572446548440c2706bed758d6df5e19e8f6a3395900575c108bd7b6b15738dc2a009705b83d78be5f6d1575210328b8f860f4ed0a6d68012943141dbb4b83a253306e3af311a97621b492503205108961334133c02c2569d5439a34f869a2290bb6f96165c1dc212e8283a26db0add98e1595f04241b45852796e07a5f6812494cc1c2161037234706d5d400c626f813ef5de066fafbc2ade90995d8a0f91349bb53152fc59fc3d1ac54590770063e5850afcd5e1574c382a6547834e15a05d7a1e08b037009d2f3000000006624640b0bca0115dca020aa9703ccce203722dc0683aa8024426017f8664ee096078765f8babbca172720c1c39e4c2f02d982138d1111642e8cc753518311e1a25e2233ba81065f829af89121d5b8e7b9441d5d1ae577a2272153b54a52580449864a1e7cc755e9a8c012c46b25c683239e8c49ce2020776f00000012e2bde65321e14087d95b6fb48161591d1f0e3503dbb47d7a54050ec64f15d03dddb98e4746f71334d709ecd544b2c292a10950bdb98910ead118b722a25b71e4610ae085ae2250442829f890744256a7e8128a34fb0b829f3e7d23f3389e7d743bcd8458f9aaa46734da7de6982abcd00e9599ad01e32defda5fada7cbe7b4893f97001fb26263a2d9f86d49e60eed7161c295ac3c50c846ab91f0c1eb37165111e2c497d0567adb0a95f510ed0c1a0000002c7ffe64c384678984d250f6e546159e9ec224cdc82a221cfd1f98201867c646262ec5e5f5988c230f0fdc3ee03993aacbeca91ed0092160bc0419a17d89ea35d1b5fbce1fa3ddc051e667d20adca072a0995e90eac6ad7b4fa3b1ecf83ffd4b1d6927ab9e44a7ca4c9465e85314d6fa63c390498c68a928c85dc167a4bc6562d6927668d6f1291b280ceb223bec60b8228bdcb4c1764fd5aa1b53746bca4c6c9cba4d64b2211634cd22b62585e3a86cc1136d16aea9028be29e449148c827d981009eea218501e3f24e006c62730d8038430696f05d8d1b8beeee6179a63f31125145d4b02cb86ac010678692109c0e42c7bc0936293109d6fc2088116358e68c429c510af23a412c4a96203836c5ff1820b1320b188324a33744c860c59f89bf80416d902022d69283fb26206ec05d09b09d21e594943ec8c987cd0310cf341e0df381811f1d38364b420421d480813508000000602c1bd9b66750e9aed40ee3dee08e8f4603ccce207694400d07550115f1c0213b76022be380000003247297971579ab2a1449c4a2d930c816d093a86ea0ac0c0dc92790d7a21b0fa60540decee8a6ec8c919cf431d07faa3ff02646bf49c0c80ce0127df181e05c043214ff82aac65b0783935b1f6565ea1083aae6766fc4a48e89d2c9b746a332171c764902a6bcde50d7364bbb2113a2688f74cb72939149d1bba916ad73fe742867c5d78ce088019a95d12cff68266af954ca8a6814d75d629a566a526534092865b90a3cab210e04e3f0a8d0710dc50b93baa165a0822be03e44e8caf07b63a50dc2a641b54f442e5b0b0585e4f0a5078a12d5be820f30583e4fa506f67720c521400000005b18b53953c4c0f9f2d0ab2eda535149ba6680f08efca1659125bd2e078653007acc5875bd64808b2c2540655dc79b48e8c728fd3a0b9e528c6384d51c4642cf64a2dca3eccb4a74ac53b6b9a53df5b60e3d8801573dda94b30596da32182ae1a52056109daa56d3853daf8d246806444c9ade865186905fbd41f2301b36005e673dc78cd7a0c899fac5631a897647cbe20671743d82cf559a41635116c6a60c1803bf36008496cd3567f73de5d037ba5373a4e5289e544e9e0ae4be58a3412ea1d69a17115d4975e55ce8dd50d4a6f4e196194468d2c43f60623eb12bc3e1d21e3ec1b3b3c8a15c356a8ec68014cd60e9102541444068bf1eb5cf330355bae2a6621a0f5bdd3e753732ce4ac39ee44d70364499f8a6f5c27d6cc324d6c984745b1d51152f8bbf69fef7065f8c29840da1077064c004dea280000000119e7e80bf113b0864b0f074e12906f956304d84e2036cf3702b7462020198c014beb615668e80b386de10c72270f22c9309a77c905bd21404f4a89042c2fe0363b74029b3e961ef8c116c1f3f0c163aa0a71f6b07fb90e0c29bd606574cf05852b003e0e7204b3091030ec5262449995c94e886ccff946eba2ca6ba4d9d707bafd7328ec475de9737460b2971fd9b26f4b372778406779b37f57c1d9e67af71d378ceb6f76537909f377f88f794e281ed1987f345fa68634f25c1a1ce234f9a2192e6a9123cfd20de618c0b4b8fb098f34608b106b07d2d9006f4ab506167da05384ff045a2240000000a2ec82ea26b99ea21c6b7a1e6117a187056a429c0ea401ecca3db735a3b6433a3872eda37e8b9a378731a12b942a3579afa337c2ca318defa36dc539e3947127033c394da83bc9dee02c51866cf28d386014590f349d0a15e4dcc73329b1701146dfdd8a7252a25037cb929e8eef94ecb83a4676deccbba71c4fb0fe220746b34d96779452e9e9b27ea9c89462de888539f00311cc2313c33010a482e380c7e7f40462fe903cf217017499a0081acd4098f4650402c3b8098fa7ca738586534b96e2804f6690429f74874e81c423bceb17656998e334e64694030c4065124220bcae8f2a4d482f2b73c0dda71c06280b502b2d7d4123ec1e021019500000000477ee942116af647410c10994c1003d0f2f8313d0a21b671740cb6f7c07b69be440ba09a1d260fda1a66a2505bc7a2bf15a9e14529d7a3ea3ae0b765effd974cf60650812d86e06558e3615599500513a14d300ed446447e503645a3ac8854d05ecb08569fc0000008607249fcd2c177f7a29bfbe267e151e9dce0ffabedc664946baa5769ce84c3ad97ed1ea314104a4d2faa46c7aa8bb04469a4ae6a09194a5cb7b9aff6bc6d1ec6cab7404eab5700af5946a97cf368547149bd436968fac9191fe2b60393056d94606d28c599e6ef2637be6d7cd9596be234d9fd87b673d1396a8f8255a52f5426c344b463b116a002401ed04e840f10dd234c41b3cf64435b54ed869a50b20cf9322e1972d83831cf87188dcf30211e2e94c2398165c480073108eb0c5311c652d8235b674048be077092e988a1210b040247d41bc44460d30914efc911fb609a24b11208424548a88977afc112a067a2445e54c47277558921adff123db7a22387aa7c46a784b8845b605107342ee25c245a43d7d8ae07ad24351301c02c270fbeb04bf545309f134ee1381f1782807a6845161eba09ffa3361365ad8828f811e853cac068a9ab8e614d07d4e2ab05e2c554ecc18cdf25301778583629dcb5e851d77b207a1d6ac0c3150b4185a53b3c8780dabf1427c95780fbc0885a9ab8e252c0600000000) ((PackedSmallAxisBook1.atIndex 7422 32 16 4 12 0 0 0xe1a59ce0e0b59c40dfb59ba0deb49b20ddb59a80dc7599e0dba59940da6598a0d9b59800d8b49780d79596e0ad9a95a0d5b59500ad9a93c0d3c59320d2159280d1c591e0cec69120cec69060ced48fe0cd158f40cb768e80cb758de0cab58d40c8268c80c8358be0ad998ac0a79a8980c4e688c0c4f58820c3e58780c2d586e0c1958640c0b585a0baf784c0baf783e0baf68320bb068260bb0581c0baf58120b9a58080b8657fe0b7957f40b6c57ea0ada87da0b4b57d00ada77c20b2e57b80b1057ae0b0e57a40af5579a0aee57900adb57860aa3677a0aa3676e0aa457640a95575a0a8b57500a6e57460a6e573c0a3967300a3967240a3a571a0a04670e0a0467020a0556f809fd56ee09e956e409dc56da09cd46d209bc56c8092f86b8099a56ae092f76a0097d56960965568c09575682094a5678093d566e092d4666091d565c090d465408fc564a08c4663e08dd563408c5562a08bd562008ac5616088f560c08885602087b55f8086b55ee085a55e407ef75d607ef75c8082555be07ef65b207f065a607f0559c07ec559207d4558807ca557e07ba557407ac456c07945562078f455a07824552076e55480760553e075155340741552a05e295180611950605e294f4070444ec06ec54e206e354d8060684c8060684b805e284a8069d549e06826492068254880674547e064d647206545468063f545e063254540624544a061154400603543605e3642a05e4542005d4541605c1540c05b45402059f53f8057863ec057853e2057253d8055e53ce055453c4050f73b6050f63aa0510639e051653940501538a04d9637e04d9537404d5536a04a4635e04a4635204a553480489533e047c53340474532a04545320045453160440530c04364304042552fa041552f003d072e2033d82d203e752c803d752be03c552b403b552aa03a652a0039452960386528c037552820291827202918262034752580331524e032652440316523a0306523002f7422802e1521e02d6521402c7420c02b2520202a651f8029251ee028651e4025b61d8025b51ce025451c4024651ba023551b0022641a8020f519e0209519401f8518a01da518001da417801c6516e0115815e017271500171714201736136015471280154611c0175411401526108014560fc012f60f0012c60e4012c50da012040d2011540ca00d270bc00d260b000d260a400df509a00d5409200ce308c00b8508200ab5078009e506e008d506400068054006e504a0006703c004f5032003e50280007601c001f501200085008000140000 0x23083dce7356b62d6a4a4e839cc52908420c008c20f735ac6316a5252839cc6318c5210621082083def735ac5ad6a4a508420e6314210906310820ffeedccbbbbbba779887644544322100839ee6b5ad62d6a4a52839cc6310a40006108820a527294610835ed735ac5ad4a49ce839ce5314806b5d073dcd62d6a5250839ce739ce53148318c02a56949ca508c20f738000018d6296a524e741ce18b20c7b9cd6b18b5252741ce6294842006008820efe0000dccbaaa79787765511433221194a30839ee7358c5ad6a4a50739cc52908420c00a8aa1a86a0a7c000029e00000a769ca7298a6299a6e99a6a99a600000297a5294a5a95a5694a4e8b4c1297b9ca5356b62d4941ce5314a410862104009fa7ea0680a027f9fe7e9fa7e000000027d9f27c9ea7b9ea7a9e6779de789de779da759d67498e6303e0f738006b18b52949420e7398212844410c41e6f59cd314a5ed6ad6929ca30841ee700000358c83def6398d6316a5252839cc6318a520c6208420befbaebacb6cac0000a2aa29a000279249a59648e28a18617e07de79d6db71b6db01a6596175d75945155144d1452450ddedddcbba9998667664540013121000def4006338056f5b541473a7293a3083dee034219a595b8a48a389b82181f7de71c75c71b6806406175c0595ad28094e518c1ef739c06b18b52949420e7398848c1af6b9ad6b18a5a925294c831cc51906208420a289e79e78268249648238618a181f79e75d71b6c0000000cdad8bded5a52739ca31841ee70000031ac5a94ad8ecf63b2d8ec761afd7ebb5dadd5eaf59abd5eaf55a9d4ea401a3d468f2da7cb68f49a681205812037f2027f201802007f1fe7fdfe7f5fd7f1fc7e5fb7e5fa000007e5f77e1f7755d5755f586071c75f75e75c00039b3996993966165d63925525134d2839cf739a06016a500e93a0e00982508882188208c1ec635cd62d4a4a52839cc529483188421040083def735a63198b5a949420e7398c51086418820a4e739463083dce6b5ad6000b52809420e7018849c9f17c1ef739ce6a94c5ad4939d07380c029080bd7ef5dbb72e5bab56d59b356c56ad5eb55a8000530142950a340000013e74e9b0e1c3992e5ca950e4c8911e3c689122c4890e1418301b36dbffbef7ddbcefbebae77df8df7db6032d72cf4cf2c68a309e7b6eb6caebaeaa69a28a279669640000238618a101e81effb9de6f7b00359ce1ce75eb5b55d49ce528bdf0841ee6b50c421694a928398c5290631084210400a4e72739d1841ef734e762d675210941ce629404a52f6b56b49ca518be0f739ce7358c5a94a024086b6939ca318c1ef739cd6000b528084a0e7010c49460f7b9ce6b5ac5ad46319273a0e62908218840939291919191908d8d8f8e8e8d8c8b8b0000008a8989858587888786868500009ca5139cf0739ee3b58c4214b52528394c501000e9cb973e5c786fdfbb76dd7af66bd7af58001ab4e9d19f3e7cd76ee54a60f7a9ca52dab62d4941ce23084518c8310400ef75cd6f5ad6b38c5e739d2d4ad26090220741cf8084f631cd6b12b4a92941ce6310a418c6310820ce294a5eb5b56909c2518c00f0380001da75b1677c5f07b9a84310b52929420e53146418c020040094211835ed735ad6252b52920400e0018a508482ebbeb9e38e38df7db2d72cf4cf2c31c00000a6fa6dbada6ab2aaeaa40a228a69e68a39639238a182071c75f75e75c70006818ce015bd6d504e93749ce8460f7b80d0856cd4337be2f0adab4a4a728c6307b80d02d8b021489c9508c16f5ad8e6358b5246341ce33108520c02efba0e03600000ed3b19c3af6b56ae9d26f7c2508c1ee6358a5a9484a0e7398a5210610882108400cf4cf2c71c70baebeebadb2caeaaaaa68a000000279a695b6db9228a389b72172071f75d79d71b0016816196015d5556a0253939d17be0f7002d0b16b0a9084a027108c2e7be7ae78df6d74cf3c80000c6fbf0bc0b6eb6caebaeaa69a28a008678669658648e38a28606db7db79d75c71b6c0699c5ed6b56949ce728c6107b9c00000d63161085498c2097b9cd6b16b5294941ce7314a418c6208400a4a72880007c1ee7000d6316a528e93a0e7314a48c1ef739ce6b16b5252941ce6318a420c42100201111eddbcbba99888575654223222110841e4211cc63584594a9524a839cc629060008218d8a8c8a8b8a8a8987878887868585000000000084838382818181807f7f6b6b04671945d073dce031ac52d4a4250739cc528423dfbb6edd9b358001ab4e9d19f3e7cd93265c993163c5830e0c176fdd83def4390c6b10b4a549408e2308a31906210820c5e739d6d5a52728c400741cf7000d6302b0850ab5ecf9d6749ca108c20f739ac6296a5250839ce09b6518b60e73dcd6b12952d4940007000862148283dce735ac5ad494a50738000314a420c4208420feedcccbaa9998776654433333332210811e4235cd6308b52928420e6314a520c4200400efe777d88c89b9a987706054403221105414f7394b6ad8b5292841cc630ca320c6208400df6d80000000035d34cf2cb2c68a30a28beebada69a6caeb8c60f7084d6304b52929120e7318a420c6310820c5ed6b56949ce728c40083dee7000d6316a528e97c1ef7252d4a98a5a929420e62948000043104207c1ee6b5ac5ad4a52926320e73148418c6010020e001b00000d6738a5295bd6d5a4e528c60e73dceace93921088bdf07a1cc635895a5494a107314a08b5b07bdce6b16b4a92941ce6318c510864188208252973dca531ac5ad494950531cc511043108208b5b0739ee6b58b5a5494a0c6398c328c8310001d7af5ebd7af5ead3a73e8cf9f365cb93264c78b160c38305fbd780000002edcb96ed5ab566c58af5ebd6ab56a54a54e951a346880a13e7cea5296bdab5a4e10946307800e0000d5298b5a909fb7df7f7cf3befae79e38e37d80075074cf3072c71c3006fb6db2baebaa9a68a280279a69649248e289b6db86081f7deef79ce6c1ace717bded5ad294984320c5ef83c21946306318f6b5cd62d29524c831cc63148310420a5295bd6d5a4e109463073dc00000c6b14b529278ca31839cf7356b62d6b524c63a0e62908318c408460f73800001ac62ce73a929420e53148418841fffeedaacbba89877763354431210000b5ed5a528000260046510460f7b9ce7398d62d4afcecdccb99a978766665554333211000bcbaa9778777777777765534332110009ca508c20f6b5cd6b56c5a9294810038004310a48460f7bdce0340b62c0952508004e1314a1110438c1ee6b58b5ad494a108394a628c83108421082083dce7358c5ad695250739cc52908420c420800000578015d00002b95badd6ab558acd62af57ab8000150ab542a955aa542a353a8d4aa3509047a3d1f8f476391c8dc6e371b8d45229188cc6229158bc562d158a446271189445520017cfc5e2f178bc00009f4f67b389e4e271399dce675399c4da6f369acd2693499cc66332fffeddbcbb8a89882726235343222100b5ed6ad28d6b6729462e839ee7358b5a929481008252f6b5cd62d6a529294a0e7298a520c6210801dddcdbdbdbdad8d8d9d8d8d8d7d6d6d5d4d4d4d2d3d2000000d1ccccd0cccfcdcdcecdcc0000cbbfbfc9cac9bfc6c8c6c7c6bfc5c4c4c3c3c2c1c1c0c0c0bfbee1e1e0dfdfdfdedddddcdcdcdbdadad6d6d8d9d8d7d7d6d6d6d6d600d4d5d4cfc5295bd6d5a4e10946307b9cd6b5ab62d40000e98a389b7e17e07dd79d71c71b6da6590180005575565405139c9ce73e2f83dc03b4eb62cea4a508398842906283def7b9cd6316a5292840000398c50842220862a279a38e49648c08808400206db7db71e71d71b0006996588420f6b5cd6a98a5a9273a0e7394c50100018422b569294e517be0f7bdee7358c5a94a48008000e174e52746107bdcd5b16952528000e0018a52106283def739ac62c210a92942027108c221483188206b6518b60f7b9cd62d6a5250839ce739cc529000745ef83dcd6316a529273a0e7398a52000010c4186079f79d75c6db00000001a5146586145d555655445345283dce6b5ad62d6a4a52741cc63148418c2208000841ef7b98d62d4a5250839ce53140400043104209c6513bce7741cf71d0d431095a54941ce6000a48b5d073dcd5b1695252839cc6318451106310020739d49cdef84a1183dce7358c5a94a48008000e1a2cb6ca2ba69aa9a279a59648208238618a18007c078075bdf36000359cd314a5eb5b568e9ba4e8bdf07b9cc9ca2739e0e73dc76b1884296a4a507398c521480a52b7adab484e128c60e7b9ad6b58b5a9294a0008a94b82deb7318d62d4a1a46741c6531484180408d16243870a14285060407eeddbb7cf1e3d78edd3972e1c006e01b00000000bf5bf4cf3bf1cb1c30bebbabb2db2ba6aa68a28a279659208208e28a18607de78001c75c6db0000176976196174410f4218e635895a5494a0e4214c520c21104209ce938ca30842107b9cc6b14b529273a0e730004b6ca2baaaa69a289a79a59249228e28618600007c079c71de0000deb59c6317b5ab5ad273946310c02f0842e8c606319ed6b9a66294b51d2741ce62906000821c70befbaebacb6cae79e7aa8a29a279e696502400086386284081f7de79b75b71b6c00196996175d75565410415124938c1ef739c00b42c5ac2a42128098e62948318842ef37bd673800015bd6d504e93939ce8bdf07b80d73b38c3af6b56aea3df37ca31841ee6b0005a9408c20f7a1cd6b18b529294a0e1098a50906310820fffdee779bdef7bdeb39c0000bdad5a82939c9ce745ef83dc06b18a5a9484a0e7394c50848318841ad26d6ca316ba0e7b9ac5296a4250739ce629404aabdbcba9887764454444444442321008c1ef739cd6316a5292841ce7398a52000008c228c1ed6b9ac5ad4a529494206718cc421483104208912242870a0c1830603f7ef800000f5e3c76ec03a72e5c386ed9b35c8c8939393c7c6c6c5c4c4c4c1c3c1c2c1c1bfc0bf00bbbbbbbdbebdbcbcbbbb7c1ee6b5ac21164221484a0e6314a5210621040083dce6b5ac5296a49ce839ce62946418c22080008bdf07b9ad6318c6316451109410a7298a410c408c20e7b9ad6b52c4ad4a4810038001304a1110438c1ef735ac5ad6a4a50841cc62948210c42100208c2103bcee39d8d6210b5292941ce7298a4000037be0f731ac5a94a4a10739ce62948318c4000400741cf7356b62d6b5a92941084398c52906108820e3e3e2e2e2e2e1e0e0dfdbdbdbdedcdcdddcdbda0000d900d6d8d6d7d6000000000000d5d4d4d2d3d2d2d1cfcfd0cfcfcdcecdccc8c8c8cbc9c9cac9c8c8c7c6815e52b9ad630ab528c63a4e8398a520c6208420ad694a4e528c21073dc00000c6b14b5292841ce78bdf07b9ad6318c5ad494a0e7398842908310820841af6b9ad6ad8b4a929418c7318a420c62084008420f739ac6306b1a86349ce8394c52108310420eee5d5c55baa99877666555514123210ad694a366d9462d839cf735ac5ad40000e93a0e08c20c63dad7358b5a92941084398c52904310420ee0000dccbaaa8987776554423211110ad2739463183dee739ac62d4a5212839ce7300048c18f6b5cd62d29524c831cc6318a420862104009ce728423073dcd6b5ac5ac0a0012841ce0314a16c1ef739ac6318c5a54941ce7314a42106210020aeaa69a28a289e69a49649238618a18607df79e74001c0000037ad6718c5ed6ad6b4086729061183de10b9ad9ca528c20f7bdcd6a52c5ad4a4a507298a4000028c1ef729aa5b16a4250739ce618c8520c020040083deb5b9ad6316b5a9293a0e7298a42102308820eeddddbcba6669778764543321100000bded5ad2739c65134630739ce7380f03800029aa8ca307b9cd6b58b59ce85212839cc510883188208c21053d4e52dab62d4a1a46839c64310a418800ffbbce6f7bdef7ace714a52f6b56b494e508c200f0e000dccb777a8898716151242321109c2128c60f738e73b56b62d0a42508398a501000b4b3b3b2b2b1b0aeaeafaeadacac0000000000000000abaaaaa9a8a8a8706b6b183064a14283860c18284080c1830609c3802000005d264c891223c68f1a3458910000000003486d214182d1fc07ef9f3e7af1e3b74e9d04df7b6db6d676d94d75d7438ecce3b2c71c30beeb8000002d3b2e54a93224488f162c68b160c4830a1c28301f3e7ef9f3e7af1e00000f3be79eb9e78df7cf3db5d74d33cf3cb2cb1c30c2fbaeeddbcbcba999999866877654433321108e28618208208207de75d70000029b29a6806565976175958610000007e07cd78d35d71c6db6c46840c3081059659640b6eb6ca28a2baaaa69a279240249800250249228e28608208628608207dd75e75b71b69a69a6996175d55955535130000465183def735ac6300b52909420e6314a520003cdedddcccaba39337876635443321100bb9a9686647766624454322111111110870e18c850a0c180f9f3f7cf9ebc78eddba72e40000001c376ed1a0cd75db5d33cb2c71c2fbefbc0b8c30b2ed28a24926caebaaaa471c51451689e79a69649039241020810410410649008e2a8012a4a720322c831af6b9ac01966518e93a0e6feeddcbbbba898987665554332201000fedbadb6dbadb6db6db1a440b55ada35b394a317c1ee739ac0016a5012841ce09b9d273e2f83dcd6ad8b525293a0e0000c529081839ee7358b5a9294a0e7318c52106310420000008be0f735ad5b16a5290941085394c5210621040087868585000000848383808081828105818000007f73737e7d7d737c7a7a7b7a5c610631af6b9ac5a8e742507314a42106210420cf9f366cd9b3000197264c78b162c38304c9932d5fb57ad5db972ddb88e0f791c42356b62c885212829ca629483104208420f39dc73b58c4216a52528398a520c6310420df7db5d74d33cb2000000000c6baf0befaedbadb2cae8aa88c1e003800031ac5a94a0a428084471184328c83ce2f6ad414002718ca205c16f5b98c6b160504298efeae89d9c9baaaa987765433221000) j))) i,((fun j : Nat => (PackedSmallAxisBook1.atIndex 3553 64 17 6 31 0 0 0x9a1a6cc10579015f81214bd56c04140e30ee53f002576334bb488007b0e776d508001f98031b53b8007b55c0cd4d4001796160332ec005da45b4c4a300176693f3122c005e0651cc473001769a573116c005da5e12c4430014415f9b30a800432d558c4120011c38feb0fe800457ecfec3e20010c1a3e30f28004386a1ac3b200118aaf2b0e6800443f8b6c3820010c57d930da80045b531ec3520010c592b30ce8004739cbac3220010dd99630c280042f8386f2ec00ab2603db8b400048ba5e2eab300121d506b4a64004013508ca80000ffcab42e9a4003ff3d0cba52000d1399ab08e800342a7c6ba23000cef80e2e83000337c048b9f5000cea0a82e778003394252b9c7000cdcd7b2e6c000336f61af192000cdc258b25e40033540b8b163000a8173b2e53000299554cb935000a8af7f2e478002967a44e901000a1b5a0b839400209baa0b8ce000823a94ba2c4001b35af8e894000424d273a1dc000e7049f00570016799133e0e000446a0cec81f0000000003e0000 0xa7e2b7579d4028548401461b7c8f7a767322dd786c53de005f5ed8df59f3775754b5d0224e6068c4477dafac4a3942df4e33482a46294abf43efb8ff424fb797409b28e53d507a5f37eee45e3546028d32abbb8c302b8bbd2db8c50232ef5477238138e2170badcb0edf89750cad0cc10a94d31003b1a29201cdbfd2091787db000000007510b009802f38f4ea7f39942749c63f99183d16318363104f25ca83c27c41629404f52064a1bf0ff84617d4a620e8f48c6cddae313a2107c40997d30da949c8141fca5104e7940223601401fee7229a744cb9db0529274815c8960f7dae3cdbe9988a6984df5fc99576d8a7d1b1e090166d24609855bf677ce38f85e554edd5c11de1dc4c5650695f505d87a3a8956ffd41148470c34d465f11229f3005aadd46d50a641d4de908611fa14b7449419d510a29bd3fdd0804ee8c16b379864b9d03fe6e4abeb374dc271ea32b9a769de3844a5bf9b3e01fe8d4708e89f100e1ac28000000002c5d8b609c0a6540f7e5f9be2467eb116e59a6407139c26384d3becc8b002446a5f0943e29ed25a5323339b3f6688e0b315858a711921d2f87ffdfb181f0d00646076e7d795e171bd517622139c5bf73a466147016aa70205492de351756eb5365aca4dd668844ac11b3ef4e8b365a9d62f14d4e2a723a01f57f5d1ba6890144e8a41032a3e0a5963d039a76d45ad02c3e2ad7037416b131221e77f35f5e4db222a3072de30f25ad1074c0d70609d0b5cc5bda3443d1f2e55195059fa4f1f3515225613d4243cdd01332e0e25a77081b5dcb81013bda0ba94d405d3d6d0534b0601881e705f8ef80000000dd600356c5f100b504e965bcd2cc9dc56f5168de0aab423383fb4d1c30df0391b6b3920f36f31617ac45ac9d4bcd5668170f8b3cd0cd79960047cffddbce3eb73fad331d0f5a7057d1c855050d54bd5866430f63214c2d180783c8bac8af8e0fff84641471434f8b1b1867e964b2fae7c6537494263097bb0644db0f666a4c7192dd71b0022590956524b816e7055ee98f27e62c81355ba909e5b8085b7c587213f5cc11be214487180263a7db86200aed60f11f338610df4c2e0fe7016d28f309f44eac3ee9c060db7eb702cebe38378e1301638074030ad16045d7e001a9252800000000a4cd123bb5654c1d0b2b42e06692f9468da065e1167897dd5a25c04e1386df515b739b482d42d5ea19887253055aab91a66bb700b35226417f958e178674cf94f8df91de1f4232c654b7a117326cf73ed63e968e4d6e2bf27453c4655f7416523a94a7b1f5ca20714727c6633458170e3eb54df4a12c08414bbc46921e03a6a9a3893115804ba6e6c812b490fdecf8665cb625e1bac5d11b20f8f5a449d69d08bf42c1491da192639023f56c07e6aa0159a0c15e996433f61d0000000b8fe7124f0d103d310108c1f408f677214a49047be5aa12e49e88ae15e25d93985e9b480000000de5b7731b1e0ca89b362474ff47a320c1628d14ff06423c5da00d200602f8f9fc9be9bc23c331c48339641d6a249629e01efb3cc6673b52b1ff04582abf3da30dc895f8a1b27dec7528e7187c80c4faa1610150db2dcbadbe7b59af30993b7f88b2c4f6f9acfb92a9e1b65a2e9ebe74187598cadb24c88e09294dc23559a188163da12f7207fc2e45f433027865849d753c973378a5be09446ba14799f2bc163f544d8083955c57ff9676a0cd1141b43132b90afdaf02f0dac0c1b4502883880fb7bb832fe620dcb4843e60c10bb1f04292129097e9e002c71303564a408eaa104afbdc17f8e102c843415c10f0694a64047ef807e7af40bca560000001feb88c7ac9231d5b86f749c66dc2bc6a6c35621a42bf58859c3a05322a7e624edd472ab6aa3f998189cf5902b6d898b2a5a17c015adcb753d2d7d3bbecf46bccd51075cc661cd2d73913a48b5ed53c865b45967a900fcf8e5b57338edde2da98c5f23a397c97ed26f643d2b13022f399625b9ad8faa355eda7b588659084f86537439d5011e20056763e7d6159314412c3aa9717493e49d69df2662f01d5d7679993b98241e493eae6757172a3bb392fa5d6dbd66b0123f5510d2a8d4fd5393f6c95a7194764ca2f4b1794f802aa364da4f3b9124e44d131f7968d3b1d43ecac21f096d03f0d0807eee3ce34c1cb4828344afa101cab0a8c6302b80880acc380000002ed1d195b39989f8b704901ed2119c98ed6f78698c8c0c82100511c50251ec45c4e5622e4710bc5079ae92f0c8845a6b00a03e51441db359ce15b1c53a503244d068f809a06575e6294eb70f4b6805008b402ce70d818a3d6d8dfcfa995c7c81fe4e7f7c51b15c4e2f5c06c9bc2b321c04e4dbc6a2ab88e3bb1c5d746ab8cc9f476ca65f2c9bbc2c7862f4f40694c4f6549c0e243bea5438de3432c702ea405290fc722bbc039836d3e43bc344c921cd4bd0538cf08280f0c56a70deb2f0ac3cc42e49d1c2cff3c91b33ff3cb1257bb11cf2242393840b53d15337b14a9dd1369800e7266009b8a000000e75248c68056a3c2d3827843dea987bc2aa862b7f3448ec6d64bfad8602744c9d9444e123e3acfc2887abc6bf6b686d233e5012f97272b2e5e9b8d37c6a962cbfb0039572d36106829b618e90f85e74d0de118605612d752b6bf540467519996513ab350dbe74ea4e04a21dc4fef46e461d9da661fcc4d1f6c976f6178b465571b5f8cdf4fb8754eba965335ce5b8b434fe2d34e3be148fdb7225c0863351b5c5ddb54f4ef4ce65d4474380794fb3bc0fb32b79529934f2057be1721270dc0b70482470000009bd2e11f0d391458740e73970d1269019fd2ab3610a3b4cf9352748cc8e5833dd10ace6ea63904aa8506a6630e9cc3ae991dea9523643360be026dec046a3309808806df74059d89aee14fbc6890b34832aa2473a397219cf2910c264b0c76560a6f340555b104dfdf049168000000d84eade5526ce3a01faa4bf0e02d69c9974299a22ddc9ec2d2a8cdce7236be777eb48dd880aa396cc6c98fdaf8a965f3a1ad104d397936c89a2fb6510d71097087ce70732b3765f52f59d30b016f06bc331f0e500fcdae0357a900db661476720bd9b16d7dae5df7524e17e83e5fa42e9d7e6379d301ca0e01820f67033f4e18be52ed08425f283bf43c356160094b8826587d1ce048185c790e07d80b93023803b460f0f344e5e21b71ce02ca9e178a7220f603396e2611c0e14218251db3181a565008efe30dd2f426912812cac20acffa10284104e11c02bc062b5fa014b3912a7ec1096e2307dfcc0000008495c36486885c180c6fa8059331d46dba9833ac31305d390d66ba23ab771b9deb181a4c0847165eaff4348d0a421842570b6f53d25f5113772ba8e22e876e226e21321a5a43da760828f100b2f7000000d02fd58c5ca076d310743cd6daf848d9f95559db80b7b3afcc5f5bbedd48b0346b538ba44844453a61148e16c69ee95e902eea88a0ef7f9bee7e219e39452312c6aa0628821a619b1225fa0bd37c038e88bee6a19fff16e06118845e9a7a67c06c8e1dd42890c7cea2b8e20db24457a323d09b679a5dd1d57945d970ccdee248df8fa13781e9e455dd015303fe555bfe51d941505a648802ee02dcc8b7fd209d35c5859aa2df307aaf672f9368a1791e42e84d6bc7b46dc5ca2f883876b314b196fbe92b56fa2a3019140f52e98dd58abbfb7857190ea93354e7b027aba8a10a5303850baf5281c292b8875d521345c026d99208cba89c80d44bf93ad53a5544cdd489406888f5574197bd5357880f5507b6824909dbf21e34ed02aa8c0b46b16aa302e053e0a5a84a7e478b108358074e0f5c7d10a98e82ed4faec84accbcda064dc33324801906cfb06fb7fe2e11ae260788159eaec799f782456b50d7d478477c3c11a0d82a769a0eb2ec842d64c000000640c3f13644d876f8d0b45774504a86b52c9e834f197adcfe6ed7f66652757a1e086c9d7f640867476ec63ec96b3649f12e1ea425feb61deb95165254073d740ec283047b1e2fbf0724cf740eb2675da91655b30254ff0048449f5b8fff40116838312b53182a4abe893b1b4d301ae3285613197f32000000a6180fa049989a93779515838f8dc7cff59189dde08464f77f0293747f3a6b50cf622bda592d59503a902c60a31ed30a194d1017cccb1216b0064b4d00ee8c33e1002055111aef581423fd03fdbfbd0a60b744f8b173ab8c6db590c7e09544368c32f28786a582c4326fef50675f125ec140a96588a39686af2644a2becfa7222b9d9ca8aee626b215c4ab1417b44989af84eaa855ad99561b55f7daac3b1ba3a9679ae63891c64f8899988532737c84eaafaeefa686fd73e1126b327f62914159fe7551670c8c09558435cd7c6618749b6b9bf83793f4c63ad1e9948d098f437e407d373ca33923808121a9456cea0454733f4ba67e76259762b28b5b73e3489dea88080d8a5bae83398b7e497f7b5b9936add30000002764971211243ce04b2d6997204fd800000040d84e2a3c9427eaad242ca412478fafa21db8fe8db43a9fadae62a8f3f8a614f3507f413817c43ca4333a8a6b41898c4548ba4083c933859c4838152b870449d62729223846ecad45ba374d49074c9279c0c35ab8e2a2ae6bbe3c9f6d26494a6fcd4a767d5273fa827be01a7fca4b7a57a78b618b8d351e94d496966003915338873a146cd9a94275744097a23d2ee72527a82064f02210d61d2bd2074e900918430f0cce105c7d0c45cb03eeb80b1163000000858f307e0fba76a8eb6f5a8c4887e640a4924f7e9572cac17014e74a6266441d644529653f20796835726116e35a20685340b95969ef548f755e23015fcbd866f2a46b28ac64c1db5e219852d3833d245238e42a31564e29e92e228ca91b5f87152ebc2d1d392705c61d104c232abb287ec61eaaa01593041460060d7e1418f14614c7af09335a1dd8da1cfb8b024d7e1d12be14bd5622056907f158041c7474129274be986b6e4068df6380bf207ee3942ad41a88b8e487d7c782d152304bc02b657f2b95f95cc7695a237754041552005d45d8914cc87d8ffc378b507f79beba5e3727615112475dda40953025c5b45bd9d677c444739b4461996b671e206123615a6e1452ca604dad024bc3965540c32fd0f52ee226214a191df88e0802a908abd5089c5f04d51e2ab8d328d37f1bbbdd177f5517b0471383150000006531a55ce3b954a6f84c7c2d7b92b37553f828ed52816e7a7fd98b7ada2c7a2a8963ceab33ea6526c6f38ccce087363380785769df2764520f4d3e3b3768c727172023034b1edae00ad72b60d603840c49834c3a7dc3687ffba1783c67557da748340a3e3fd53d75393d50713cf0e93cb788389c0f3612c337b0f925ffa32136401a7c331908af2b5d7626e1b514b90f2cc7a82cb58214964a06ccb4b4dfaaa77f7299eddb46c551ba08d3b5691fb4e025ad01f2a36777a04233b9e1ada16dcb84f9854587b787216f84e1556c612651f596844c663e96f434f2f42f467319c4cd23433527bb660fd96c0000004b09844ccc964c6ea1b21144af4c9bb6c059b09576a36b0592ee3ec6de3a82c6da7514de56e459a65fbda2ae8d59d28938670938355a35e3aaaa37eda70ca782937a3a0ea0000000968b388cbb8682a3085832194e9ff948ec5f4505fc3f60af35cfe73dcc592c3dff34491726d572a843f4bd4deaa292a2b75f58b6606995e83d79c695b1a4c2aaba4298b0296e10d0785c712b462999731a9300038cf12f7f236c9fa12d90cf727806ddc03da2bd5d51c517b4b615b5a7d0ef824052747f4d70c51668eb8a678d9e5bc7fc4f59864baa804b4213424e61366ebe2e258b40808d36d3352c68b226f97f6d10e864eee35ae6a7583d0a5101733431292aebe721d46f1deeb81502660e900318dc7d0c350f03a0df71e8844e1c874a77db4a12844819c6499edb4750ca473fc146fad000a4b62486f112394a4f9a9b51823d5164995b64325c4a0658984c4de1e9377a5c264f9023fa912070ad2184ab1ff4d20448fe13743e1204ef04159512f0d80f9e090071fd1181e206c96112fdf90a6148000000c9034ac88847ad0ec3ad018a969a637c6bc254807885745d5b2d3791e9717c38677ad80c51e433411ef955a78251dee34ca9a948e4ab4743d947986e438e0d513ac459300d473f6842308046c579bcdcbab74108ad4da1a90716b62ef4ac6d637ff2927119576569e277cc4e72a61e67fba264af259a77828dee869fcde88aee4185331f600bc6498164737853706a916682b54836a647037a40e3113de26b390b012cca043c707529cf003a8106357825222f902cd9211ebc891e3d0f1767d1167f2f087a7e0000003a26ed4d67274afdda25ce7f24e04a247e6d2326160e1787085fd10f8dfe0f22e10b7350037c7037ef8f2b05863c34ba26ced73b92063583b22139af42862f40d3d13640f92c02f028a6501ec354516987501ba42d2b14218dea4c938619a1fd0ea7ff46b985426990401a743e670d3db50800000088c129934da17fbd8295f8d28aca8189613dc99280c686b7b0fd18ad67058fc6ed93858f8b080e7e1279ce7906cea400c3653ec15d837debc2c0f5e97c46a47569d46c1e2375b54d64bb8c64a847427ef9966dd08bddf183408d7db8b08065979659a3853fb084358991f8268f135286dab378341477e44574d2805899113ff4b3775a4142323341355b3a8b5739798138f6fa1f689e1d2fa007587194154c7a5869471acc45bce1854f0e5c43203e43763df48a3dcd1c3db96683aea68341633bce3c8007557b691a3b6c5c3b31b1367eb723459f21269220b6b12183ee2251b7206c321fea0085bcf585a6f8857b007d182db0cd2a722b4c4462cd64e5a534b2fa27f59109894f0000008cda40ae25e4aae43b904a69bde3fbb54ea16db48d6173cd9c611755e3c14999b821803a0000009b200eca7200bca79d9a93c390442197e8a8b9324fcba107c6c5afb785f8a822e39f92b49851d08899dfb2d35eb80cd1b152afb6a14bb9d63eb36793aaa3567bb7ed666e495e6f325f1ff462ef9f5b95c2cef2fabea8b5afaf27a54c28cc5e76b78c7d9c06a4a07632a3249d9f97e3ca5090c2d5ab8d9f9eb933079fea169a68b73a93f839bf3d2079fa6daf8055101d639c723e710232a0572723d60351896c0a24d18034abb8c0b3701b02d12a4c0a7b499027d11740885e20021dd158082f7e101cc8c7006bd4190180f150054bedc00c138b0045b03d0101970002c7ec1013c42d804e28e300973010049579701342b4c040d5cd00c1cf040147e47004f4a9008dff2d022e24e0084e49b020d8e0806c15280154c0b0030370b00a11ca002350f50077fcc801f1c280076a10000c06ad012f0e8404a36da006683ec01957e100e688fc036ee970058e2a400e2c370057618c00da75800d363e803294d8000dac7c002b879000385200000000cd79942ed7a4761cc239e229912055b7fddb2a6e4254e8d7803f1e8b7941ad99a61a75abe07affb467a3cf9c658eedd50ae2a79a21e32917b9e789a69c586f49f78dcd20e7438e056ab41818096ca75d867d7559de8168aa45e73d409c46b87f7912613082253b27aa4d6f77001a76dd508f64a49a35e9c31658a44dd54641ac528cb744d5dc7c4837b7c4626d34414b3558e1c8b88416a327a2b518705dcf6690704e5f9775e566ab9a4d76df044ca09d84e5ee86f8a877506e789410173a3e1c0333c76b8e37b0fe339c17fb32adae52d5e94e271a5da3c6152d2bc4ccc3512d3f3eeef4834100122fa99ab250c24022198bb15f26c3109a31b000000093861e00c1889485efac682f019da17156298a7265fc58959182b2fd2814a3d35896df26449f5c7824067d61188e618898eda842fa0da274843e138316c09765a7050d050c229dbc210ee86a0a1a1bfc4d4c04a257de16127156a090302944751a2e22dddcc1462b7009dd75f84b795e025464ac10cbe59083a533840e5c7a018de16017e8b8008f271408d0b4c03ac09d01781928050273c073b7480317fc20084c490007d9b403b67d000e39750002b4080328e5c01b711e00651f90154023008ab9b80388676030d200019d08780b2b9040475b1c01c546800ae65a800000003e710241eb985b771e1b041d7790f0aa8433616c08d357c21020f06ebe5c22bef0088e9cc1e106b0697a6c13d0a20359a440710f10492200093617010916400cf91058298807075100fab4411563a0074e6800c3666da73e1d1c4f26f992c5b63b27618c5bd8c55a47b38a05de299c6a9a5d59010e76e5da31ac3941612f839f703128029695f556d17c6604a0953ea7fc1e05e644e778840d9de2162746e451ca47536f182a991ebf55ee84a979efb55aff5f15b7bac04ad610073bb102523d801fa31002dcd0015ce7002ffc8018431001c65c000000dd4a72ef8333b78d25bb0224ccf7cac94c12a0a2c526468790278e6690d50909f4f304f4e672182b40a256383ced80098b290a6f5002d7e340e59640ad26319742a04c6de812ffa411c35505e6db00931a04e7c7c1b2ffc0b34e1103ec0073cb1a154037076e49028ef6c26363833f8c91690fd06d40f80a63100000000a952c8b01d4425f6be09e9d70613d481512a401205e3e7c081ba8bd899a0ec39c7ce14ad4905c4640ad5d8c48a03e12fc0a16f2b38a0a83823ca180d9727110bd502e952c0bcd8e1a5a3b68876201462c0095f3ed25b718b8acb9a7d68ca90091970f05948ba694c85da0f7bcb534a48883118c86b3062022862770feb729d431529345b74db4e9d60b126b931d4b5032374047558c5ff4d871c24005ea496cdb51ab1a8eaab4517aa07f29c09cb120c03287dc3fedc1e5d788141be30b065b16a223252392015a0b023abd4872bb46fe3f0a25775902665c74a46dbbc944d1623fd0626c5bc168f90000005257a8823414ffacfbcdeea6a1fb062b230a1c579301be17e14a2ea0c4233ba1173ce14d26a0db0056ff3dad55535a6386a7253d8d292b0d5bd4b9a3e0a106c2c9f59e56182e249a3f7cec1234f3ca48583656901c0f1d7fd7b842be700876d5c394523ee02454711ba441fc1980ffe98000006c635c0446dc392208b8f47151f6629e20c07aa00c2a3c721b9e28e14dc2e5094280c6d3b7cdc4bad959472be489540340846854b2d9102159f1390000ed8b004b298c8aa817c18c020ce0fad258d575c2d8a24a9aac8bf0dc8c44a768381d90ca977d9488879b097d51a4732de583a4a5820a148157356fa5186eec296d801f68aef49e8728714a266d215e83b18371569386fb108296f171c0f36d9bb29e50426e603a90c24974bcb86e5c1e8b0d866a70b4686103663ef263ddab5d3a255d15e354f3dc4c137a481e1622750f0c98a90901ac1a772613afaa068f1e283bda122def05be7300000030ed3d28ea8e4acdbe21f9c91c404a147fea32605836faec20659155132b2f4c1218e9410dd2675b38bb5692dd4fef5956d99da3102b195319d04d340f2be719240aacafe43a5531e65f45d99731efd143cdfbf4740b8bef14f09a8ecc13da0efab1eb0d27b1aa20f2cbee16e726c663edcb8000005b5993a517f8d85479671832ca34047eee906fe3a505893da00aa403972252be2831739b1294680ec552ac0f90851c9fec178c505ca8f0c85d302985436c4b488195c94dc58fedfe0b365725ee35fd3643b4fe86ac259658a498b7c8abc94051b0348f6500f2dbc2612443510b6550dca9d6b3c79c4a94364b185ffad87886198b36fc40b34f5befc005b8c2003af81ac6fcc43af4e033ada3574a459c234734bc8b7bd91d996e0f7562359f7bdd90537c51f5b778a6c964348f2b0d487143e1c2f3f48ca867987ae80f57f85b85542e9aee9f7e3903a5f9f17761e364874dec85c3b2c0000043cebe72ae36cc10a9635f0a595ef52c2cb4b9c85edfccb1dfad571af4ac4be5011049eaa58924a891c475933cd11b7e502f5ae664e598a91cd10aaff0c731843e19c54a5c807c789feaa525e00e0c194bf6771726ac6e25ec932cc3d469475943d0b25736e4775610c73ac26498171d6d0ca4d9a67eb1f3094d01c2640dec8f6d2b9973f7fc84adf9b04bed5a964e1320cb9ce3556608d0fb399473e5abad00f1572b1fa6c0b52490861eb6bd28c8b701b877c2b8592a38b17c5ec5f4a585d6e6e419c4f21e39b979729010900b1ddfc630b70b0953378e22ab1cf5179378832000001f861745d31288caac71d5cd07da11a69362b9f16fbdae5d96b0badca02cfd94478bd46a0f9089ce108467cc99cb187c2c37a1336cb3a8d159d8092ca0d1fcd1694ba0000001fdfe830d76c1ddb182596e7ffca539d9aae0e97496422da308da66c8bf0163823746d54d7da455b9f543f36af35a55c533fc6848690cc811491bd38a18d26ab98678084264a53c3d4b02413bf06e45e2e0aed5f2c73aa6f9b2d5a7631339bcbec166fb7d695032c43f6d6da65ab5d0abaf9e15366a20cb938ce092a8094548b34a8603b4b7c627931d8f07029446b026a1664c119ce898d97880925bc97133f0a1edb9c2f8dc8b8a130ee7520bc5e40dac67ab0d07297a5baabeb26b5d3b79b86bf98485c458f92af1abfa66b6020c7b8e113542195810149b541bdff06cde80c98f616bad80f856000000bc7faf41f39a833c1c6ee4ba48384b4e19244d1dc3f5076abf9d2195a1f61343b14b7662008a2dba91bc7a9927921702d66932cc968db87bb3f510bfa87adf8cc50898383a2d3df43f62b689feac713f789766d10578716a70e2592689a57b79eb3eecdab5d67d16be3fad4d415a6b61349ada55ce78971c0119d26210ccf4229cca9a2499d5e9b2865c562308a7ec114f0e22104b701c68b434a06d3d8e556a7494e7e9745512ceea32fd17315a146042484810c1c8b4e83c3ecc0acf96452d14893048825473c39423d0c5c507b86d748974604e9fe8cb59e2c6429b8c7eac9115f88000007844f2d9f64df6a52e25774bf4d5304399310c2e59e1ab7969fcd9cf89c977ab66b2468e89ed1cc4d75af5b1d5fd0052def402a5f9e006c28a800cf09800346e140026dd000045f4c011e05a00172f74000000097f462e2177c21d715a3e5970f19d159a25cc55ab3bb4541e3cd546012155217605147a46394f4def5552e0e7b52fd56dd3be35de55cc1c81530f1fe52d1f21d43a7c9553335f8538757134d81789d5b100274f0e7d5d54a6a5e539bbe6d3a82c5e4d408cb13199c9b4ae77609265410448e256d922a501e47a6ecb53268ff24c80d8112bb747d496661ed2df9edb4a7d743d1fa855846dedbbd19e1fd046a160c91a40178460efda426b3ec3094708202390c160884f00421b23d5082da82c21b01b907e9b01c1f77b1f225ce094b88f889ccac42b5d3199c89132ffe457e3344209df1d2ad28dde8a4a92d08499dd821b41579d46abaf621dc0f176d52d23655d5e2ffe424396f2b1bdacf0c7c09060335e33cd711809918b40c03e12c57b04499d8cbe6f4a52a3b5106dbc8082d731dafbab1abd7f6bbe38b3ded8bf86c00df3446a999a8e0cc4c3915cc3ddeda44943382fb18c97c0c3cd9b343da977c596a82c0e8ba46245c9baa2c467515df0480b33e449b2cc1e72af0674d5018b3f8000000171fda01a102077660c0029ac2155d0029078045e0a6820e1a55c5b86f0bd0f80e98401debb2df7445dc121c3d387e1b61a0a9c5282501a1500000089f9f1b852f532ad4e354f53c8b887372053a5dfcb3d6e2430a3093050f74f9604161e5ce7a490ffcb0fbdb918fcfa9569284340debae77247a9789e5397bc80fc17328cd0c06fb2aeaf099a906b3838818715439a9544bb50bba8b5db6622add0b0c323439ea750395e75607db36e06696943046bae98ccc43fefb8cd83195acadddfb1a1a8c92dd0b258217f3b7c8b2fd753a175b0755759b527a55e7d2d427fb66d64fdc82c8a099b054cab5ad675dfa9c3ce57db406ef4014d46513b11a17aa6372a216f71e9bde4a677b688fea11b64ba46e94387527ce8dba90fc289147d7e1914007d93db5ac7c667d1f12e2621532c434506a48914fafbe4f51f46b1df1772f8be663786c6944e92e0bc1a321c0f2e14000000db54c022350e99dc9a3e9f9df8aa849aa8e82b6190b262a64ad45f2dc6f2a50a70c699f12e6edb98637af08dc34acdaf51318931e78ca6b204c6b7de9acd9521a63a14ecec0a138819d70dac6ed8de06a4ae364f73ba4ebcc40c3f8800000771c830f8419f278d39afca757576c7c4298634fb1284e5c3b14b9e76947c7436496751e9e333b62a3c84ec1b15d942015215a461aab4be7a6393eb592004da0a231c69de271b85cdf4fe120632cb6cb992e5d899f98979353ae89324e220d052685bc38db042f07d0c68d081f56d5d224872f3bf8b84367249ca5d8e5c3f0a110c35bea0c4c291511b13982145de824abf0012fb6787876efbc9e9cfcdd34e9995f95f28f4afe1284ab265896557f6aefc792ee1c2ae484480c251ac89e113d03cdce1767e70e2b1f5d6d1e33750370f48cea5345bbf3a33790d5868b89ead80fb36143b921743480e75711ca960c640ed7c14df139679fc0ef43e7cc851cc0ef7799c51b4361b1266c120aa981d7ae04a5c9390000000756892cde12659e72590e69ef9553977e0045b591589b04564e1becfbc1601024022280ec1f58068264c03a720101d08d381046d58060dd6c04bc52a016ba0e80a0fd440942e440457413025bd0c013948d408c1dea03839e90189387810b8b8408f3c3e03b9ed0016b69880741490099a21a0455a4f01e5e8f010a67ec07b93b403d07de013193380f9af6806c94f40209425016d1bf80919af808f4c4a0397ecf01cd4a000e1d79c08bdfa4040a6a001a9bd8008da00c057d2e603ef353018715d80c0a46404430a801f0dd9001f8b0000749ac0000001efc633cd6a3d5c6a7f95970bfe191211c9dc85349c0c28c9501a15f272d1c113868ec9fdb46d3f59a1a7abccfce6c1d0335ded02747d1b1e4941a0dd0e1933349187a6e7173dc6603c8b1403a02a70322b3b0540ce90452ce503e0ceb03141b316083d414f44dc13d5a0602f636a033723b02e1b550096ec30195755012f8c2008d0870184e7c0062aa70035cbf00b6b4b024206900500f5001d1b902ba3ef02a8be30253e1f0185c6e007a5d7026cd6c013fad700856d6029f4dc011da3f020ea8301f74b2011ae20008c8e2005d4e0000322a004c82c024ae7700580b002a7927029cfa801ab58800026c1010fe620085197010463b0198eee001982700000000180af30038a2d004255600361acb3f4b108fbcf1ca98c374a988e6d710d82e12fbabe493630a65c3b42086ba6289c7d84ccbf8b10131247aba46a8609c95e0ffabd130598ca869000000beb0b9e57a990bcdc79cf76e6e021613542998c6614fd2a46161e94f212b4a711b55e2095a131c8d3c8bfb5167bc623b9077cac0516533a4d1e585fe13c1c62f27a348476c3137a5053bea7011e34ccf8ef9271d6b96b16bb577e3daec2d61c9c04bbc83a707530583c240d842bdd79e507d90c367992ba24a25dbf009d3c2808e1d200690b6c0290b3e00fede000c80dbc008b9a20039b6f01b733800d598e405595a60295bb401d80b900cad17804f53ca03cb38b01c678000d378a0061d54602cf96700b284200ce18cc02966dc013d61001c736100992894043cf0201330aa010d6690083adc0024de92023f0f800608c100cb13440688f2a032908f01197cb00a93118044dc6801574d0012e5b6809122a4051b78c0268ccf0128505804fc83000a3c66002da0d00000005e10b88ad10ba717bc7258691200f34ca5aeda66b03ad31d55969889fc3482f56c05d4eec01d127a00c7b8a805dd3a402a8d9a0139a5b01f08da00f6638407b414c02b05e3016445380f37d100783bc402d4a09015e3a280aa799402aa5100157a5d00999a9805577ec03c59d80150545008791a80a90df0012c270021471c00baa99805ceb8004a821e01b444a0051daa0070ded402c15d200cf480009b30280860938023c19800c331e0048f55007226f002ad5260162bf50134149007b378403c18fe01f8f4300ea58e8039dd1001b6bc40089965a2e08a14a77ac5ea1b16bed2a166c01d941700c6d228044a3d801d6841018b85d00752fa4038641400f89a20052c54801a389400ba5c601b70a800d57a3002f6db400a27ec000000002640970127d28009dd7a6052e9c502329c7810b74e0082faf60415a740272c42013158300819d4405333d5028d8888149c9cc0a1df5e049d0870210deb01026448079daf50fe907c82f76e1cacfa6620806082062eaba0287e5b813c54e8084c4ba041ef1e01ae2df00d4258c0854cfa031f6cf018e29c808b891c0410bda02d0f2a010b74e007faf600392e9a03103d7018692800c109d404e30b0020ad3a00c6c7eb8313a6807846fc03333fc01794b10086fae4037769c0180b4e0088bff8051e55c020ad3a00f953b74c698335389708018166e007b4b1000000034fa421da7b9e4a006f34f010569d10010569d1636cadf1856c21b0b6bb3d80de0814103dd8a1f017aa180050271a9016061b40147be1d0137ba2e01159cfc012a106000d45a2801000ee500c83ba400b8e72c00cdc6e900a116b8009d7ae30092ea9c00777f7f0071522e0078c8c10055a34a00552bfe00528e59003778190037607a000a8d4d001f948b0007b4b100ea4b82012a2d02011f1697011676ef01104e0a010b60850106730100ff0eba0101857c00fdd35900a09cd000000000aa07ea9da6747810a32eaa5ea01c5d5e9d01e77a9a05927c99f3ba1a97481b7c94b3bb6592356f6b8fbc90fe8b604ddf893cec6e892093d1871c46d0850c3478830bf69a7dda53117d9ec181f339239be08b85c38dd5b326f0dac9fdb7c2853ac699fd344ad924e6259fe8c724bb418bbacef30b8910a5f5ee8a8bac44cbf657787a884be8530bbe108311aa06e7644760e837227ff858186a40813bd2a0c0ba3ac105478e01592a6202246a94000948f40011049009adc160136a810026a80a4000f7770000f722000000015a4b472ea17f7965023507c8e576220fda44719c3827ddab344d9b38d773467da3a994c25ae561499b68022ac4c9039f56df004a4aa800980f1b012dcb6e0267b25404be9c80094d069012505ac022eb2f0047c48680884c0317fa25682b4a284c0425c8d0072dda900db8f6c0146ccb8024923e003fa333711eacb6121a18c4758ce943f624e0a2e110f55e63aea5e089964f5649f32b646edf30653764fc823a8a39cd4f5460a9935255446faa279b549a2b49c9889322c0f9cb9264d7e0185c9e8a1de6ec1098f8938fc6a54a12a26588891734908955de3a3d381a2c2587c1cb45b433026605a0c531a8cb40b02ef00e0df1f11596a608deb6c38356e0711ea000000248e42d32f08a9630a44753df22b179cf3a93a68d128314734997b3acbdc7de5b97f82bd74a1b95258e61c5a7098d23adadb1dbd2c8e9a530791a50053879900a703b7814d94d68298d8a4052e26840a3c31b013637a7821c3005056da11a0a9c364014d7d018232095e044fb94a08556f281046dee828e8894043b70fa084fc8181416651823404d904101e2807fe2f6c0fb06ed81ed1a6403a60d9c06c301240d73a58818ef8c103bae32006cbf4540c5a830816e536d02d0420805370a8c093c623810be96a0287224c03e1177807a508000e2c8c701a8a9e80401f90006ed0c000c4c9fd016ed38802fad69005504d9009ddd7301249f16021e44a4051eb5d808c29ac0103fcee01f6c390039fcb4806b862f00d5c0c6018caecba34db743a34f66c4d9bff36746a07d0ba4348500000000) ((PackedSmallAxisBook1.atIndex 7422 16 15 4 12 0 0 0xdd93f921ba27f1837193e106e027be0db84f741b5e9ed836a4fd986d027af0d984f561b207ea0361d3d206bfa7a00d774f381ad09e6035a13ca06b027900d574f181a9a9e20351d3c206a01f810d384efa1a607de8349d3bb0685af710d0c5ed81a229da03424fb286782f600cf05eb619e27d6033a13aa066aaf4f0cd64e96199c9d1c331d3a1861b473b0c368e66195c9cbc32a139586509f280c367e4219227c78322138d063fa7160c794e24186efc2c30ddb828630a7010c593dfc18a47bec312537b86209ef40c384de018609bb030a1374061026e40bcf7dba1802bb603005769860126cf0bcf6d9217de9b142ea9f5f05f126ba0bd05d6a17a29ac42f3135685e126a90bbc4d4a1736da7c2e6d74d05ce2e950b9d4d22171aba302e34f448549c6810a938cf216d0b9d02da13380549c6680b5d4cc816ac99802d3932e059fa6580b3f3caa166c99442a52324857f36430afe6c7a15fcd8dc2c413198582a62f0aff4c561528f8902bc0f108573a61d0adf3c3415ac98582b40f0985641e100abc4c18157078242abd302855426010a9e4bfa152a97e42a312fa8542a5f10a7e4bda14f077a829756f2852eade00a5f4bb814ac9760293d2ea052325d009be8b90146e971028a52e004df3db90a204b6a142e96c4283d2d685039daa09fa4b4c13ee968826fdace04f3a59809da4b28139ab63c27352c584e3258709c03b081346b5fc268d6bd04d22576099f4ae4132a95b826392b503a45560097f4ab812dcb55c25bd2a984b3a54f095f4a9612a8951c1d22a9e84a32539093f4a6a1240b4c024c52960494252809213a4a12249484244128e8482a51908f84a2a11f0944423c0e8703a44d0508e24a02116ed3ec234d27b845bacf208c349dc117693a822cce73845524e308a239c01108b36c224d26b844524d3074999940e93330421d125e843624b9084f596810ba72c42151256842624a90844394c1074928820d124f0415a49a0823492c103492481d2624504062486080449040ff871fc1fc923d83f5a47707e638e80fb291c01f5ce3683b83c6607c748c40f82717c1edd22d83d8245707a648a60f3e913c1e6522583c7a447078848860e94d0f41d29a1b83b924330768485e0ec290ac1d6121383a8a423074a38400e8290701ce120c03982414072838220e3e90341c60e0503881c07070448060e0070001bdd1fe036eabf706dd57e40dbe8fb81b591f50367a3e606c247c40d808f781ad51ed035723d606a837a60d1aaf381a355e48347a3c5068647820cfe8ef419d91dc83381bb6065857620cb0aeb019651d4031eaba3063d573c0c7c8e6818219ca0304338e060867100c10ce0818255be8304a379060846ea0bfe8dc417d91b682f6a36905e746ca0bbe6d8817591af02cf335805c746a80b7e8d40167d9a502d8234605a056820b426cf8166119d02b4b3340569665c0ad2cca015dd192029db31e056a36360ab68c5c155d18982a7a30f053456140a826c1c14e1181829822ff051955f40a32abd41464d79028622ee050845d40994cb90132996f0272aad904e945aa09bc8b4413611668267a2c904c9358c09808b0812d515f02303ab70460756009446ab41265154823032a30488453e09028a6c11e8d4c023722940467452008c28a3011491440228a284042b64fc0856a9e410e513a82162271042744da0820a9a010415318208a25f040344b607fe895c0fdd12981f91a5003e9449807c289200f68d2281e6a24103c9447a078088e40ee4d1b01c5b23003aa44580716a89c0e6511181c91a20038a343a06e0a8600dc150981b8a20f036944160644e8100d61100019131fa033d53ea067a87c40ced0f68191a9e8032343c8064687800c510ee0186a1d802ec63a405d8a7340bb54e40176a1c402e8438005a2a6ec0b454db016921b202c4435c058286a80935cd18126b99c029d532e053a864c0a650c78148218b024e7308049cc5f809398bc0139a174024f62dc049ea5a409414b20128a160024b42b8048085600900caa81201952023e22a00464853008b90a40112a1440211527e042284ec082909b8102213301fe425e03f064b0063dc9280c7b91e01de4234031ee44c071548700e3210a018f62080320c3f8064187c00c830f201a141dc0322a3a4064907280c320e1018631bc030c636c060cc6c00bd20d4017631a202ec6338058146480aa28c40155517e02a882ec0554c5c00ab18b501504162029262b8050105500a018a7012d5144025a827804b8c4d80932097011e4126022c6240043cc468084188a0101310e01fc621003e8c40807d107f00f730f801ec41e803d843c8078987600e840e401c461bc034d035806a186800d440c8019e8180031902e005f985900b730ac015c81480298c27804f984c00954090011681100215020003f183d0076407200d880d401a0c19002fa02e005740540070a094011d010801ca01d00384032005e8054009cc09000f200e00173016001c801c0019001800098000 0x3ed648d2248ff5b624d2440a999877666544003887766654432220187776554333211009978765554332220fad8da49244087776445443221008766555543321110ff6d6401a448998776222544332098776554444322108876655543322100eeeeeeedccabaa09080076654443112198766544432211108877655444443002bba98877756540008987766522343210fb6b2368020088766511143322104b7ca58da4408777655444311210dec000001ace717bded49d2739463083c00700008776555422322100ff5b248d2440be2f7b56b4a527294400041ef738006b18b52949fc0189a636919876654443221110842518c1ee70000034e7baa698877645400399a98877633544309787756543332001919191908f8f8d8e8d8d8c00008b00008a898985858886868786850000848383a999877000644543887776522433210000692c6912400003569d3a33e7cf9b2e5c993263ff5b63692440877765544432211088777776550400137876500403112100010403f80fc03c7cf1ebc00edcb9eb9e37df6db6000035d34cb38876655543321110ff6dac8d2440db591b4480008776555433222100ff49648d220086676653343200108888766544322210877765534332001088744565432211109f3e84f9d366800000000992e5cabdef6ad694a4c009462083dee7000d6316739d498776544332110000c80c31c2fbaebadb2caebaea77898756544440308f1a34588022048912143840a14098777775654000139d27204410035ed73400baa900086676053366988776544312109998776665004440988776645432220184000081b6df6de75d71c6c006759c5ef7a5a95a52728c200781c0001ac62d4a96867660504013128c20f7358c5a94a4a10003ed648d2248f6f9f6f7f8f7f6f5f4f4000000f3f2f2f1f1f0efefeeeeee0000eaedeaebecebace9394a408820073dcdd009c9baa9787555dbd9d9dad9d8d7d7d6d6d6d6d5000000a77988765544430089875654444300129876655534322100eeeeedccabaa900803ed648c94488776555433222100a1a19fa09f0000000000009e9b9b9d9ccb1c0002f000ba8a2db2ca2baaaa69a009279269659238618a18607df6db79d75c71b6c0877262253343210077a88987765540009887765440031121d7af5ea01a7468cf9b366c997263ff3764689000855766543322210093ed6c91a4409877000655443221ff002581a448f6eb12692488cb7778a89875654093ed6c89a200800700655112423287765534330201007978756544443220a998770006551142bcba99998776554077a88987655400039988776554000322ff56e3448000d6738bdef6ad694a4c009462083dee7000c6b16a88766555433221008888776554333200877655433321100098556765433222108887878685850000000000848383828188575655433221000000dccb111a8898d9c3970e3c376fddb76edd9ac000877655534322210087776554444322108876655543322100ffff80b20691edcaaba8987777063877365544321100dc0036000000032d72cf4cf28987776004540131feddcbba999787006ca7273a3083dee6b40c0aba0797870161519b9a987565433302df6144059440ef79bd6738bdef6ad4000523194e51839cf7380dbba999877000161567978765432210008980007115651422a98736354431210091a45912440000090e4290a4190400000000023d968776454333121084200781c00018d6296a980070046454311299870604540131218766554223222100a0009778705654438360d83a0d8360c8320c0020b82a0a826088220898877736354432008777363544321100ffbbde703bd80000029a37873644543121008776666544322210fb6b23651000fedccbaaa89800078867663534332100a999877666544003eefeddd0c0baa0988770655443221110df5b6a89a408d4ea34da7d36974ba5d2e974ba50000349a39877756544432210aebaa9a400000288a29e69a29887764543302010e701bd6b38c62f6b56b578765554332222108766654433321100df5b6d8d22007876664543222100fffd6b8d8408f779cdef59c80000025838773464543200106867666522343201a0d0281409fcfa7c00004f27b3c9dcec000000000013a9cce671379bcde6b369acd26934877622245433221087666353433020100701b00000d6737c5ef6ff6c2880b28898775655433222108447665544432110ffeb648d220098877775654000317876544003112100987756554332220187765544443221009877666353432110d1d1d1d1d1d100c3d0c3cfcecec3cbcd89806765444311219847456541312110fdbd258db4485aa9008007665111aba9987565040031df56dc680200ddcbba9997876660eaea9b71a408cd972e5c800063c78eee2bb86ede9787666544433320df675c68020069687765443332008765544444443002bba9008004745654a9988876005440137876544330201000a8987666544333207876554444232100fbdf3c00003bebadb6e78e37df6000034d74bf3befcb0c3187565433320010006968776544333020876445444403021198776665440031128776554333211000d258d2249240877655433320010087765554332222108676654433321100f6eb6d8da2488877765543332110ffeb636d1200fb25646d2488cb7778a898765504937d6c8d22008776665443321100d6b59c62f6b5ab4a000094e518c1ef739c06b18b888766555433221098888777060544039988765543332001ddd0c0baa09887708667654433322010a9998667665004038898776554000322ff59002ca200ddf57ce317b0015002939ca318c1ef739c05354c9987665553432210988887655433320087761151242321106687765443332001d2c6db6db44800017b5ab5046919ca5183dee7380d39d6c59d487876050403221100deaf7ce317b56b4a526004a31041ef738006b18b6668987765443302db7db6db5d74cf3cb1c7103002f000badb6ca28a2baaaa69a009a79a59249228e286185f81f79e75c71b6db6c06996589ce76a52b49ca31841e00e000dccbaaa9887887665534322221098776222544332109877765544443001ba98776665004032877666252433210024fb7571a4888873336445430201e37db6000000000d72cb4cf3978766652234320187777655400032218607de78001d71c6db000019987666544333211083dce000006358a5a9490381a4b1a449987666544322201000002eb6db28a28aeaaa9a680279a69649248e289b6db85f7e07de75d71c71b0196996146698877654430002f7d03df3cefaeb9befbf8df7fc6b64691240edccbaaa898000715a995877665430029985756554223210d800000359ce2f7bdab5ffeb6469124888676635343302018755655554423201bded5a8000a4e72739d1841ef701aa52d8b52508ffeb6464a248cbba9998007006558875565542321000f7befcefbeb9e40037e37db6000000d72cb4cf3cb1c30befa4e5288000839cf7000c9876665443332001ba8898887655400097787653343211009987765553432220fad5134924483387734645431210aaa9887777600544ab62b56af5aad4a74e952a34280000000009f3a74d870e1cc952a5ca3d2df2adc6888876665443332001e78db6df6db6d80d72cb4cf3a9887776335443207877765534332110fe696348924866aba697787654407a998877565400029877650040322110fffedaacbba9880017872622544332109659000008e28a18407e07def73bcdef6006b39c5ef77876664543320010ddcbb9a998007001b6a6988776554300c6717b5295a525394400041ef738006358b39cea8877653343211000edbcb0a0098877069988755655432210887665554332210092492491a44098776665224332108777765543332110feea4c6d2248ccbaaa988000766588875565540301219877666544332001ffff9bb23401baeb6cb2b000029aa9a280008776555433222100defdce779bd8359cd3146797876454332110ffbcec8ca200df5b1269244800338c02f6b56a09d26e939d17be0f701a10b16b0988770611512423a9876554333020108f163450002244890e180010a0c1a999877000655443e38df7df6000d72cb3d33cb0b54000523194e5183deeee0dccbaaa9881119887765544432100bce73b56b4a4e4004410eefe00dccbaaa9118117226253343210feed00bcb0a99880eddc888b99a987608659a58648e38a28600007c0f77bce0000deb59c6317ad694a4270946307800e000d77cbb7a99887baa9968676665403be718bdab5a52929c811001d073dc00358c59ce78987765334321100eedcbba0009778709887764454431210e7cf9f2000388001bf86fd7af76cd9b766b0000000d5a74e8cf9f3e6ad4000527394631741cfee0dccabaa9778778a89876655554300aba987700065511489122c4870a04180fdf3e7c01e80f00039ef9eb9df8df6db6000034d74cf2cb2c70c2fbefb6e87666533433312108208238a286181f75d79d70006c0000359ce294a5eb5ad2728c6107800e0000ccba99987766605046988776654322100a9998776660201550e42404d10047000a249a449a4252550ccbaaa988777706098847665543221107787777706045403ad6d5a4e108ca3073dc00001d1bcb19a9881edd99bcbaa987600baa698877605040197876654423221000052614d2440d3a73e8cf97365cb90000c600062c38705fbf7ef5dbb72e5c016e7cfbaa0988770464543a346850a13c0369cda6cc98da5caa4e609462d6c1ce7b9a0b00a990866760533efae78e228a2df6035d34cb3c71c0002f000babaedb2caeaa69a28a009a79a49649238a28618607df79e75c71b6db6c098837334645430208c1ee70000034e762d679778764540013121ccba998776000121b44b5b7535150e42c98e485bdfedadb1b4819978766654403003fff9300690d2b41451893440b3eaf9d26f9421183dc06640005f17b5800ad2935294f8be0f52c0b7adccdedcb09113aa1922004279a4f2464a00228a069c9877877654432210ffed6d71a24899999978770006555444922ca240080128c40e839ee0356bcba8898806114221c92425a4c49a98776554333211008766454423211110fc36f4963401fad9248d20409a5901101651ff5a6489a4908d20010000009234d3490012aaaa80017000db6db6c0b810015501feb6db6c6db6d09a98776665334320df6d5b8d1200000e0dcc0002bb1124920924f249109887776655514186766665443221009877666544332110ffdd636d0040fb5b1b4924407877655444322110ff6dac8d2440db3ae3081000a988766654433320aba98877770604546988776353430201fffbab8d944087556543322220109888070600151413ff6b2481828808070056544311219847465543221110f7bbde6f6000000beaf8a987556552423201e00001d1bcb18a8992686765443332108776555343222100ff5b248d22008776665443321100ffeb636d120087766533433321108766555433220100b6db6c6d2200) j))) i,((fun j : Nat => (SparseAxisBook1.runIndex 7422 17 13 0x2cd366cd9a6b536fdb34fedb5e2d9e6cd9bb5de86cd3faf6e9ad3376bb3f6cd35a1b77d9ab6e9bd06cd7efdddf7b4b66fadfb37de84d9becf5b34d696cd3e68d9afb6db74f9ef7e9bded9a6f4edd37a06cd3668d9a6b43fffad7ffede9f769b746cd35adf3ed6cddbeb7f7669bb66edf7a5b34d9ab66bad17cd37fcfbfffcfe7fffdb3797fbf36d3fbf79bf6fdfebeeeffffdd9f6cd1bf4d687ffbfefefdbd39b35dfb3ee9bd0ddbecd9b36d78b66fb757dd35a9b37d6fd9aeb71d9e6dd1b74d6b6ed35a27ebbd0ecdbe7cd9b6b67f69af1bf4d6b8f66fb357dd3fa7b34dbbbe79ad1ecd3669fdaeb4367dad1b37ff9db3cdbab66bbfed9aefeffdffa2ffe6ffdb3cfeb7fffffff7dffd7b35ddbb669ffed9e6cd5f3dd6a3e79fbe7ed35bbfffd7ed9bff7dd9b7dd3b35d687edbda7669bf4ecfb768d9feb7be6bad3e7ffe816ed3778dbafb67669b3e6ed3da1d9b6cf1bbedea7dff5f776bad4b66db7d6cfbff5bb6fffdfe6f41b34f9a3f6fadcd9afb4ecfbde07efff36fffb5b9bb6d9eb7ff3d06cd3fcefbffffb26ded9f74d681b76ffa76ffafaf9a6f47cd3dacd9b6dd1f34dec7dd35bb669bd05b66fb34eed75b3b34d9a3669adcfdff76afffeb7b669effb34d69df75d9bbe6bbd3fdbeb4ecd75b2fbb6cd3f74f68ffdf7ff6fdbf31b34fbb3f79bd5d9a7cd1b7ff6c766fb357cd7da1b34d6adbe6bc9ddb6cd3b74dea7ddb5e3e6fed16df37f8d9a6f4fe69fd7fbede9fecdb67bddaebefe6bb376cd35a5dba6cd5b7ed68ecfb5f3779fdaf37db747cd35a3b34d69f9beb53f34ddb366bbd9dba6fe6ef3df3f67ffb56cdf7adb37dfbf679bf8edd36eeffa7f4b7effd9b3fdebbfbcddab76fff2d9f7b77edbdaddfe7cf5fb5f6afedf5b376bad06eed76ead9f7b7f669b36ffd7ffcfbb6cf3b36d7f6effda3eefede36ebb75fcd35b3b3efcbdba6b4fbf6dfa3669aded9afb76cdb5bdf7ebb376fdb7adb34fbf366bef9edd776edbeef4766faddf36de91b34d9e7769fd9dfa6b7ecfbfb0d9a7cfdb75dec6dd35b7e6bfd0eddbfdd5f3ce696dc46eafbbeb75b7eddaf77bef3dfa6bd7effdcdfcfb669ddffbef7efafff74d6bff6fb74fed35a33bfd6effb7bfd7cf74ffddcca4dfedfe1ffd7fbcdfbfdf5b3ffefcd63187a7ffdbbe3df21afd71a5b7fdeddb8eb6ff37fbbf66fbd0fcf7ff7e0382003f3c00c3e805bfe10e034036bef6af6b3c310c00c000036cd35a3e6dad0dda6be6cd3ff8d9a6f47fd7fa1fbcde8f9ffe5efffef77dfb5a9ffcff8fffff4fbb7f68d9a6f53fe9bd1ad3500359 0x9aa4cb26072db95b4a2a4c123b907c7a23871938b644fe2370e985cc21a0af0277febf51f56f847af3cd1e16ee075cba41ccce316fdb735b46d726a1346d9e0cc664eb1d588ec1c5f6af11730b6859d2c4d5caabe54b29bd494a1a4f7270933096749ea44d1d88c444d21bd0808143f69f04f367723a39c60dd46ba3461970c5c6042ec16a0af254e29113e499a4a123991288403f41e48e7c6ea34618b8b8c56e28512c08983f41d20d185c82b413f08f84101ba0b203f8134042000 0x6eeef5aa6628ddf6ba4d3134e580f4dd16d0c198d3e3cff25c91ea9b91607aa613200e3d769a38be4068121e82dae312be8d3dac0d11f12af1d5de3ac0d51f9730219b7dec20e6040dfdfe06037f7885d0dfdecdf1c9e9ca8c88a23c356bd4922144dfdec33e9b9f30cf8af6ad33a2bda8948261f86106987e3c1e45424ad18f005a795bc016ed5f37f78688fd40165e7753128a329676a28c4e719dd179fa003553149f49b51e7ef96c479fc5d9bd54711f3e25c447cd69e7c8c88550447ccdf5c7523365e9d48d717936e3148280f0359b3869643474d1b22d5ae8a37df51b4f5f7d4ef877df5199dbdf0463ed7df53a28c0bddba31f23298a477462dc3d4cba282aedf634b041f51a3bd0aa4dc3d05055ba28e29f7bd2fc75d2edbf1d757a07f7e3e0f2f1d74914bfa1f744aac98b5eba6ffb57aeb51615ebab2628197bad9c3c55fe8b26cff7e91ecc3c7a886e7a70fd9aefa724a9d593b014e1a620ff7b169c34049c479312b051e4d4e1ab97e446d58e4933dbfb410f0f034f733db39db5a01921966171b4031fb685ed374891ea3ca4b30dcf292cfdda55bcca2c38299cf076c9297752619d037ec90257753167ce5fbc59f0081b6d128b3e350d5ec76d43586fdb50d57752d3ec9acbeb8771c93ae1dd32e87e3f4cba064cd32e818b5dc12062d1f34095a8cea1e072d32effae684b2d91b6c56563ca26b77bb789adb62b309ac56ed98e08f97bfb9ac24efee6cc705b1596eef5e517f57028162b70fab905b7feae4140b621522337493488cd1b23c41a19ce3a65d0e5d2f8909f2364dee62becd88f757b362b26f6c2bc2a5bc5f72c66c3e7607b70f9de0931633587e72f16ee0305f8ba7505fbf42a8d677f88957e9c02bded8270ed28551e65be3abd8aceeb9ab11692064697ff108e3777c423ab2983ea3493eed47aa670217ad0aed6964398c1780b1d3d77e43992549c33bc9525f005f0f61597d446c565f21ccea9992b69aff94e89b01bb5ff2d8921af47ac82b8c1bd9eae309cafe857665cf726e9973cf78b42baf590feb760a99c042e7df7010e0a98194514e34edf7da4ddc577f8a7715e6b7dd7b6a62775edbb8ad3b7d2369d49b05e55bca15fad5da1e137aff0d01fd6305c07f5bffa37e51cdee137b23279fa882b3a302b3f503c1b721c54cc653d9626f6d63d89bd258c9a3d75fb0d140d21760003f981cebbc8d69ce6eb8b1333783645af9030137c736e5db4655b0dc538c91c2be3d95f13c55d38ee4e04fffc6cad2d8aded2bcb478e5472d1ed8c46e2e363132d1e65ca36ba99729b51265cacb47c5209e7b3663a682bfce1011c7663acb47848df94161237de37c90ef78de1237dd0705d4b741db69edd07014583d4b2b470f52ce3fddb5b2f9ddd0765a3fda56ab98b8fa58173d517605c64f8f5bfb8200b056de54769dafd13bca8280351d6471595e0ef38feb5bb8b328d309314daf27a563bf4839805c871cd153cd839805af27ccbf59d0f32fa4fb9d8c5601db9725807695bb601d5d49213b1ef190be786520e88219494e8c0d722b8d6d9b6ae35959a7db10e279f6c4571a9db6120722c126b357290b06ebca4216092b8d619496bc9f695e9976b4e1327ba82049fa20f40d1ab5226d68bcb52778c180335e3042d7c1f3be29307cece2001c0650361b1b540d9fa73e2e3ca7af8b8ea06ca8e7d4102755d50409b91c96a1fc12a06c871438da950ba83272d4c8bc4c31095373e6f1db87253bdfef2365eb4c1e53bd7f1c93c6dfd307e5ef872947bd09307e5ed1acc3fb01eb635cdc72d3f32ca77b6bcfe3f3daf3dba69dd9a2b4adc2a69ba132f505b31d743e48875d105b3dc06f4c2b701a10dddc069e20673527881ae71ca040f1035a7abf57569ebfb4d5a7a3c40cfd0874013f42800dcfd0b004d91cac0135738cf103b80d5c89370e972244c7104ca41caa0d17072a6c4141ca8132921de7321c87780bf321de82d9e7ff20b663ae882d9c87793cdfddde7c911bac46505b854f652ee150dd6304e22abe9e20609c4788168171e204aafa6eb190ef4a77aa8cbe9c0aa3280a4a7df3bd6916aec4a205abb82307545ca371d517d4bdb6fa752f67d0dd4bd7545b36058d96cd816612b5781984b7f1897d2dfc603b6523c18c2d008c630b5b9f476106e7d3556b185a0ed9233463c9c8cd145dcf62fd17722200479f888021e22220045dcff69bb2ab001b75b7d6d89d6df7eae75b7a2ee736fd027244731e49911cd7a271b495e89f63fd7a2744733b702ff2eedc08f273b7031fa6d5ecc7e9fc4fb1fa6edc04473076c881cdf5e4bd0731acbe3ec027ef8fb4693fe3ed0768fffcbbe1fae8ec0b2ce0b20b8149802c5873a140859ce842c58fab297c63a30b24945c091cb88bf59583506bf211a4e56c8469c9293888f24a484690c5d570143174c1550c5d0acfa33022b3eee1d0acf99a99cf2766a60e3e8567c18ba61bd911d986f68fbfd51330ded2696af1449a5bc5e52696d2ce154bbc5e4552e367204a7facfd269618ba06bf611d3aea12990598020577b06f6b9159800d91fb4a3119f40cec467fb4a3d8031e150bca07855350a0ea6cd42bec69f8b09a855c4fd882f9f887fe92e2535c08b89453be2c186198a8a7cb6d71ac8f52106b23401881be5141406f93591b53cb41884ebe84eb7067832084d470c822a378841bafd00a9e845c75ed8da97d7b62621ac7cfc2a4b77b175a2dded8e730c82387d3d8ae91c86fc01dd7abb1e674caec7b7e01b7a47c3a84ab652dcf8742e58acb92c114f8741b8ea42506e3bc5018c4e0dc705fd27950749e0615a538eef581232758b132ceef58bad6d46acc4663b59a90493294d35e4ca51dacf6671f5650a1507ce4bb9f81512ee6850a8ed667d1315b041f217c95a1783a8ad78417c9651d68999d8323c4411ccbbeac4732ec19064124c3b1a2f6bfc7682689139acea244ef1b35766529ae25f4f464a535467479b4e81497f1bfa2243029efe3f445e50c3f24d71c0e1639a3b483ad41a050e5bbfe483ad71c0f6b2a19d3d247faa0f4902ca36e9b4db8e1636f1bffee672ecd8d083556fed38e576f096395dfed3ecc7811cec7b9fed3b992ce7a3cc3739e8f846c38cf127cae387a07334988cc0e0dbf06b252067d5a9481cd773750d35dc17ec076012a6ce5934a9b437ed2a6c1593a710aee6d14fd4182b3d8e6152cf621f68ee5845dd2ab6a9ae0197126b812a6d237be490c8dee74ad4be19d2b45aedfd277027e5d9ec9c9e5d26845d3049a114c8f487c4daf28d3c558f234f1daf2efbcfb56fc6efa6a71d49728b6802ad9089247b28b7c6ef323d035fb4cba6495a2b70aa622941ad5809613ed64258514a00e5dce558b40b8e6f305e14a00c46d8e6f205223c58814949acfb42102925f8c1eb1871e3a0d601aee83522263a0d5463bc07252bd438f31cdf3fb1f7e12b95f1a56705aac381bcdd5041e212c4ce62173c425ba4ae2aa5c7cb8aa9e212518eebe95463a5e2dbf26e5390b4b794e4ab182120efe1fd6951ea9d0eab2995e212c737e0da293e519cf7f98b834d6626620e4d31a2951068efed7bf0302fc53cb2620e81a343c32068c073f067901cfdbd8659bb25d881cff84c388fac8d6e682ad4676bef26ec05f6bba9d9163b236c9682c8dadd69b236e691b8f46915ea4e5ff4193f20aa5f385a37a4cd8da06e607ce6d4741f386c6d9bf1ab9da6fc7e6d29bf1c0f31aed903cc21971b1b53f216beffd60ac6b6ab41d60681c1946120707afc3b69b16e24bf770b952dc4ef230e61927c82dc4de981b59c3c84cff53465843eba941cff5645abb885bc9fee2114e7addc8539e5d2814e7bb8859fea85e4a1e01bb1805fadfccdde12410805fac326fe3888d57f8e2b7381828adce0251fb738017ea408fd42b9023fe99bf005fa669023f600c5d376d6e174dc811e98033b0ba60095dd69802e856d4b4caff40bf5a724244569c9389094e84e24269c9265a620379969c1c4914a8c9ecbd3b1222af4ecc9ece2420a34f89099862e242327b1709daa98b455aff53d2fc5920f4bf6a248cf88aa4333e208f88cf88be16dcdeedf28cf89a89282b07d4e60ac1489b0a52d226e0ac14db8e525536e210cd4db882b0592c16c7f64b0a554d92c1327fb6154c9f8ce65327f64b082b002a9971640aa666604e67599802a9db35c0aa74154c2a9d3facf2928feb279a33facec5358363b14da125ec534feb3056002fd5afbd001ffcacc0c5c3a72c9225e598d6d43a73cbc801ac930a031664c29af96eb7884b2bade3261454c111a67e241a34ad01d80f8ee11d153298bec54cb7cf71532b1fb8784ec7ef83d8b1fbc54cae11d65834007e9ca5a93fb4a30a20ed28ecac47f8ce9792ea20908f1195abedb4d9c908f1c9660ec4725a2c238cd349e0b95b527827014c669cf07c4ce769e037e2a6656431d69e0f2ba8c4dfcaea4ef56d11174c1f9505d3000cbd777352b55ddc8304e8c360c139a22e114e688ba97f9a22a8dd92fbaa3764eae86c913abbcc7fe1a6301be98eae0e3df776a061ee00ecfe7b80efbbe688af5b1f4d3bd6c6964ea2aba593bd6c6eaebc49fbabade06eeaeaf5b0eb0399f623f377cd0a908df34404a77cd08fcdf110c31b061dd1eb034ebbc474c7d4f11d8f581b31e3fc46cc7dc4e1b31c31b491bd15cea46f4d98f1eb047e6da783d574bba3c9909c6045a3637d563780df57a5c200d4e970ed7081a57d2e172f57ce2108e437d59247808184e73ea758b462f128ee17ea75ca6f04e9d15af14baac1c72ea2d6c59e6bb5b1776f83af9ddbe03c50c7c1883c31f08b3539dae2cd4c8bb5d50e94d3200e31f0766dfcfa52573c175f5da55e39924528b9c093c883b024fa7b1d731e9ec629758127e5d4244eae0ba3c911ca3f89b6c175e26debb9789b50e3f82fa4fe87520d3fa02936ed15ef70e09457965b917b27d8658640f41961dc6946586c9f6a7b47780e4c90aa3e9cb51ae4e72d5264864fb213d7b79e84f5445493ed688de34f1973193ed5735daee4af38d6c1a5d65efff27dabc39c39d6f0e7cc7e3c39fa0a8c6cfe82a2cf1ba0a8f0e729e755540a79d555029e75a4587ad71a10b4f06c4f0bea6f4c8abfc3d322a659cabb1d49ea87ffe3f8c2e29d8630b808ec40c6023b2f6dff85c26d804c7709004db1c82db082b97404db19d76bb31e75d8d5f80585ff65dea93fd96bdb726bd74f9aed6c2b6050c7be86ed5c830ffcf1e66f2cf9159ddec7ce67778e3939dde544be7f0f423095d5d08c745678c459f4a256e2c73c95b984536c2b67c4db374bdb74150f0874ba274c0b440fc0f8e2ed103e3a30d6dec3b45360b731d59e868c7572ff6080c0775d7fa0e21e5fe8743ac29e9d0eb4c55743af6d6db3d0059cecf439a4ff2eae6086cf4013fe9f2e04ffd10fe746e09ffd52a272af54a8ea78d52a027fc87879e15b3b542eaa73450baad00842ea813ff70b7ae8077deccf9ddf7be4928dc27ef8ddf7b44509b0738e6dc7061df4f30438e6db3d034f913c0564e15276d284b9410a0c6e5047b8c5c7de4884e625b8fb9e891adf87a2418915c7df1ef231f03588c3c329f24a643a7c92c1ee9f2547bafcf8d1ee9620b47bab2e7393decb9dd55eb2e753e483f261d8ea1f2a27fe87ca2ca572f63d419cbd884e7a457a139d998a84e7df10767037c41d546df102139dcbd8b9d7624158c2cac5b630b62417265343c9c99465c86f20d13c3911f44f0d40ea70fcd083dedbc2ab7de7de5c798a855de9f2cc2276d384089d9664e286f3f0bc7747badb8489164861225881cba2862074e1f97786e0155de1b103a7529083a94ab71008623b9aef188eca55aaaf45d0361a85e65974ce635a4d3ade6597403609d5d00aafd172d56f18d24cde65a35ce9a6c99c32d8d581d9b57d60765d9d981d8e1450356385166597e1fb5798787efafc5b3d012540f52c495048ce6434092a0f55b4ec73d56c14d0f55a24a8fab1c81bfeac7b2e8c5d5bbaa23a545e9d8e95092a213fb796e84feee76f0ff3b9db84fea9f582b9ea7d67377a9f59a5574229fb523be70bbc465452ef17da936d7823cc8c2b5a9f630ad3d89a48808cde9221afe8e1df5a9f65d2b0f5803e343d609b272e95da3990641e3f4fd5278fd10642359180298d64764d2359041902790204b09e4081fba00bc13c0dfab6901dd7fcd3561f575842a132968be4a8a5a2f87b945ae21ee45a2f54e6b3841539a5a2f07a765ea01e9c3610103503d38c8ee1933323bfd4a4c8ee0f4e55cfc93ed573efa1755cfb7622918add88cbd437621573e0f4ebe5ddd5becdae447e0f31a90dc3cc698414db9a61074503b638327580244c9d6289b36cb8a26ef4463ac2144de084c7086b48b01a0656849c18e0c8bbee2c71cdfaa394b52245669472964cdeae03cd062b80f6267fff4d899e6817118d9a05d899ee9fc2ba3b2155701de7ba34fa5a2f1cb7469f53c7b1d9bcf1ee9b893c7b1a7d19318657721dc08da5b3602368dbb608da0d3e8200e561e080394810accd51dfaaa32d49c9977e6b2a16a79ac8cbc178a982288bb63e5f22ed81e3cd6579e12b18f01cf6bdc4e8928f713d796d47a13578145dd7968e7b759a6e24c3cf3e60bfabdb56b9d187d5ae6d1f573a7d48465d46e74ec183f3eecec70e0b7dc3a382d864cd54bbbab6ac7ff549078f2bfa37036afe8fe962e61093eab984368bfb68cda2fad38452bfb45f53a3f87cf4ac29c295a6272911585889f38c30a27cf94885684d7a3bfc01c602b468dd136c3b15bec69d7c6071a75df224272a3f2c0e7b767a169e0189ba4b08170b1b96bab1040074a7810018dcb538cda74a5f087761288cd01a84b848dcb4b10f8b6fa22bd459e88aece46a7c453f4688ae42cb58551e2e6e614c2370398308dc6e599e668166ad4174a6bf0e01c05c98e4448e8fd281d92a278aa02988f41c07a903083d34467eb4b5c35ddd33ec3df241e5429b59108c8798151e21e614dad1b967f33ce8ddfccf38e2204b3f99dc5419d3b715029875c540fe675b5b703f5e0232eab7808ecb675b3872877808899b7027e266dfd8850a3bf620266dd8d7f040b635f9b04d8d7899b4e2e06ce5f2a77ab928528a5b6a14a795384cda1c8b2b3182b277cf81bf2f8a8dc5d68101df64a0401b58d271f156749c7c662d271e6d63b8ba9658b6c5ea9ac884cb6b87aab7be6ca73ef67ea9e6803fdf53282ecf7cd971751336b49f4a47ad27dd70c6d825a4fa7e236b6fcc7d1a4fadd301b487c99e9aa7812d02a44c6c80a914d5371f4aac81c7d257cbf9f368d62399f0a1bf9f36b749b90511206e41003df57bb993ef9f35354e98987d98a6262cd99c908b3668bae587eb517f61fa59b35741e46c59023f3f9168c64f2eb366787832a1d55f29234423fde6c78d029234d841ad469419c899dac5ae1102b16ab366d712ef90b5c4a3779832e6b89788a006d563a701b555df2421d4010feede298ccfa6055781b55691da25e5a4752522b1e0b48e6327c091986ef5e3a056e578ea7b3ff6ddca5a134ac0dabbf6ee61cefdb9ef587a657bd66fdb987e0e48ea504b923b7edc63b512dbabd3c4b6e5fa83d1717ea179385fa812dbefdbb8cb3fbc42f4b05a8ff7890a8e4045c2a3801c10a8e582ce4e213103938801fe8438007fbc17185476fdb851047f16fc001415a0cc996c408ed010cd0bce0433f25e6869408672ea563ca5bf9d8f280c50100583141c4669f677119d5544eba355518ada4ee57e96ec5a4fa5bcd10e110f6092fa5bb1e514cdc56064a211acd84e65de1a272f6f1a82283bc6ab5f57d6c9c5ac3bc1a3ebe31c1f359b480d1ac3e6b2b2fd6ffbacbf4f102b2fcf9ac91a5b5d864696a4060e395eac26dc37ab063ca2257104928a714c4a09393242023e2c908262525d03dfd455a7621333403148f0c2662131d2140cc474854ba0eb85872cc67277a416b859f9cfb098fe73f12a3940ef85c678dea1347095e265b0100e111a7ac437ba9968164f66518b134ca3fef916651e0810fb2cd098f4261f65d1062f4c744183097ce06df44f560b7d1b74429f46caca93097b1e5240b1ed67da9c7b2736a71b528885ac045e216b75606194a9d87becc5669dcbc48602216ac249aad31f3f0ec9b55a6ff576e1e7d3aa0a84fada44f67eb69632d76ee1f8cfeb691614dbdc45852dba300a88b0a0eff04da6396f1369d1e857306ab65f03c87c73c0f3cc782241a88d0890688501e668b057893fcd3ae24f8f3345a44ec221691675aed82fc579e6ba731e25fff8764abfcfa9970ec9d8e67151763985cad53026818f479fe6f9d1e76818aaabdc954aaaf64d5983f2af8ef5183d78e102d86eeccc659533d51486ccf545387e7aa02f6ccccc664d5e437c528190dfa73ed1411fc35f17013e1ca607ccf52981e7234a6045c0deb3d63254a6044f87c527b32e7149d058019bd416031e2f5fe4c78b66efb1e2fb41086167baba185b92a305cc1dda31e2c4f86c9abe63c31e537edcca42b1fff7f97bf85b468e8e17847fa384e5b33524b74a0b36f142ca310c50b1050e59b7e8e147bf060574e55d2d1d39565a4634b9d2d1d395737a4b87c39a2f4daf4dabd36bed2bf4dae9cabd1c2cca4d624b3292795f148ae86a253a2df10148aa4deb2cce4849a6de54c9e158809a78562536f2755962bc883579be13c55d600e18998633eb72331efce6fe063983fc313e8e12053b1bd6bdcb9b9c637af975efe7ec28efb1ca724ab43b79c96dccd2cb7682f79c90ad490a49f0df498a2149200688f47801a503c20068814e9211a44fc2e0621e2f602bce485be86902f3216d7205412413215048adc85413a412dce967ba81f18279207c6089d81f181696b7b6282603750a098fefa63947fbe8f5432ef471f00bbd063b62ef4749d2b4799507ad1e3d50de725d1c2a7a3c70d076b31c3458f68c06d63dab50b58f6a15771a596606a054e34b3e1fed32ff51f6a3797b91a8dea248871388609d559767a3f3e831752c412818645b3cee1ea3e620a2f1349edfc7fa946fa05ddf91665a7436007a92db110c85cebb3f22c5caee23c172bf8f0fa0f9d36c6aa719a3daa9dd07c91a0487efdfeac8def463ba893dfebea3e065f0e788197da5d159f1f671acd5a9ebcd958c1d9cdac6c91636b1db5c65737268395cd9f11d36261d8af14cf708e8c0dea84f14cd3671fab478ea7ead4358b3ec8c156cfb24ae6c620bb1413737fd66762826d0ff11b0ab87da6961a73b3ad869c34592feb0d16689203458868ff7f888f0c751623c32dbf6dc2cb6fc299f7d3226ef1f4c8672b3c10fa47cf0421e193c10868b25737ea3ee8e1099b0ab24c3d772e007305bcb41cc14d2f87305cb80c48a07afb122951f71c52547dd5f6b22cdc964547d8363dcf7a3e75e0a181c7dceff976473bff050dd129ee753e017b9d405f9a7b41f337b9d7828759ce9c7b491da0762878d058bf5a50162f03b1bba7c537e4361774f90d84537e2ce73b58be8dced6229bf03b12000bb14156a0597bf81d04883e07554f86f5a28d355472a34d49fd4268927f4f2ea49fd7050faabb60407dcd4a8cac08162e6e3c58ec1fbd9248cfa0e02bc9c919e6d4c87de303d21f7848cf8a7fd6f6e29fec0547ff9b015229ffc5968053ba5b3134442a7c4d169b971345650aa269dec15d2d8502d7b3a6bddff999af777b3a28f9258bbf152962ebd9d387b027e2e1ec6295387b1a8c0fdc123e9ff7043b53dc039e5506ce4c929be08b24a5b00ac9291b390e179fa2194ac7e8836a7951f66c7a7e880d9cbf705c143178cdeac05e335c0ab0e757029b07e52176c1fa93fe0268b3a319d7bf65c675f7afe18a73c014675fe436f5def0df46203c37da21d1efae6ae27bebe1be8676d259819db04e08676dd6e5883175b91488f86fb66ecf84ac4469a73264d747889935d70a064d7368b2e56cda2c4c8997bab1861d250c6182644abf3c9c44afcfae2f95b92b8be86c741d6a2785075be9dc0ec7fa770adc93a662f2d7ce2cadc883ade1beb9428dfeea84b4c852a12cdfee75251c611d49474c84a05052f128142281dde38fdcdbca63f72e2ffeef18762848ee1d8a386d35c08e1b42fdfe1db48478e1b4224b35078892dd3050ede826b3d119d305dde36589bd5f5962756e97f11d5ba48cfa44a76ab81129eadd32a2a223f0d5b7fd8b22b278e148ac805e5cf6136ee44f14dbb815e21848b20a0dbb8dbfa61a110d2515c01127ebe870df78287bf6e0e630308be53f2997f94fc48a8d60a6570f94f91f6da700c6433c3db4e02623448c1c417b4e02018ed58ac99a985702fa3b06b0be8c453c2fa3448817fdd12207cb7804972b46a1e1cad03e5b0be8b4e026b46b1f73c9353369194f3abec636632cdfa2659a3e4cf53052988a47d4a622e31b0601ae0df1806aaa3cfd7aaa8f1806b87e21b0f56f51806f0bb13225c2ec00f2f0bb126e8e0cc49ba5878d26e9c2ec1806c48bf97c9122f65409f73a245f738e8cdb3eec6336c3c84dfc63eeba2d64af11bc4cabc45a64f19b608a5df9137ddc06414a90c278a852109e24e43442db2ee00f970f8903e5dadf60f97cbb84278b303eacab2d1bb9b50b46ec5a94762b16a7d792c5a92d1bba6debfb8e9b7bbac011b543024389f8493ce6fe124083b1707fc24a6a24ae3693e9ab8dbe124fcdc7044bf370747e4a1cc0e7d546b039e3a3ff84956e753d60cf225ef0a7ac2cb6cee4155b427ac02786ea86b5117e385d50db9b4c7628f2d5d50c9eb0cbcae5f032f2b7122ef4f6662ef92ad343e3aa5c378f0cd5f95668f5e9259a3c9eb099c1b745d377466cb489285ec5224bdce2489294adf878652b7a4a894adc540ada2a295ba4496ed8ad1bb8af8608d1a37784531d3b1bb5ddf5421c5ac5e1ff4dd38bcf9c376ba44953d61746629beafac27490beb029bef001e95f8f390a57e552e3f3210871b3a1421c7f320785ce54dc6b5d2a38e20b97545ed1f99d2214138799bc8109327ab16e85928423a404a103d589c3ce25d3252fa82992087871f4de7743f920868d855c3da36179617832638c0ce4f0e303cb0aff45016f1713fec1157d1bdbbfd802f6efd43107ebd5820d1381b50d7da86d42ac117b773879a7ac3e125ef67217983d30905e0f4c21799660056f9df432179b318d06798c511df3d1a81d6bd0ce075af0ef9ff96eda71f832188a7e0c8da7107904e8ec8fb93a3b05d1d9e7a6737679e8f2b2b668756b679e9d1d942124b9e18fd92e913693193ae65c2b91b4750ae47391687b515c8f4ad82621d2b64d4df4ad8fbae26f054fadbb133345a4ac4266dbb12af1f3f69abc7d302f0510c8054144177070510d2b64e8ef5e6d91adce05a4c8f235a19c65d821111b235b3f50dadcd8c56cd8f6315a476d18f73207463db18a810f40d62c124c2c801ac69af7f6c5a6bdd88d80d63ec714b924b2252e49a861aeeebe086c62a24d6b5fbf022e03d74770f9892e2b7e62501eb5b2f5a25b7bb5b99c092e8d3bc24bbbdda034444f540d11165488f053fd60f882f1783e25c9c8adf8a5612b7e1929b3795e8f483e22c92dcf270e279605512223df16cd9141fad6f0b46fc6b59953f9bd2654f7563b66c9f9dd81441aa25ca306a8a3c051dd9b0d5095c5063c2571a5ba895c545e9eed74c4a7bb5ed9b235a454a6357f9dab8d5fe54a67baca4e8277e14e14b15b0f24c5193c99d73edb267479263bf0d6ab31709430cff70eea8ebc05baa308f4eea8d321f7e294c87f1395321e8419c77f5f2cb1dfc575942da50f28d9a5ff44d595c0119a55af6846956ce616ce10d0c13b76b4304f3d8d0c1b3846d289d7640129f4213aeca2fb3e9c64dd2baec98d5a51fdad0f947f47a068e041441a3811e0f746082e5b6d0d28c10b827d11ec42e9fe59dd50c4bf22fc5e7e500ab79f9442ea36a88bda8daa4b971f3a3e101eb55dcfb1f3a2214b51180852fd0d6214bb1061e44087148e04c77f41f10eb73356882bfdaaa60aff0f9c7097f7499c25f057fede862823b7a02256a1c0f6f40d1bbd44f112b76f43141068ddc5040895bb7a1d44f346ef513fb7a18a08ea27e2820d1bb8a08112b76f428e84fcfbede851d09f9f7dbd0a3a13f3ed81ebf2cd7e7da573d35d336377e7deb96f88afae5b740605db35cb69ebf4eb68eaf53adbae5bf286bc047bb3b6cd68b63b63922d8fdd9d7e7dcfe11ff5982ff473b3feb2b9623901ae5897deab9631d1a8a34e75443ea19d51b20811936daa59d51ae58902b42d41055eb599c15787d4b5bf91f52ccfda0abda2d65297e8b5a8f76153649da054dad7c7055eae58f6744271ce67b1210399ec271ce083487adfcb415a42e549c31292e133d6a4b8f2174e1883787697a0de19399ba89e4e6648bfde10522fff0db48bf9399a63cf86d298f387a58d1ba68e8346e87a589ccd5cb17e7de72ae9d1d9cabd7aafb1626d67d86a9b59baffe6d660435f8b9f719efdab22ca68327c1c26d662962831473e9ce34fcfa73664831b8d992d0a03664f3e9f5dbbdfaed76eafadc238f308508e3d3018238fcfa79b59acad284a1bc1ad193ef06a84a16ec5e5d6fcfe7975b42509aa8c05657f35784aefd7de1280609784a5fcd509409bb2755126ec9064c34e44dd9786039b3e8292fb60fa3d8749dd741931d88eb8749e829342509b5988d5af3e623567901be4e9e4073fc17e7dda4b9f9f6f203c50406a74137da06b0d4ed0e072313474279019e31a0eb678c6ddde1220f77788018a89c4361a54a3ac24149fa955244906e767901f603e870380efa1c0b9873699ee61c4a67398728702f93a7e7dacad3b7a19189ede86462565698dc8112b6372044ad468e112b6372323134742058551d0ba89e68ddea27e37203d2d95720f4b2cc903d2d8dc8a3a12cad26d6608955ba602256af5c6fed5b3a402ed6ce9047b37f6d2c0a08f79549823dc02ef2a9300bba581402ee08f66fedcaa4d2c096ce995495b3a52c0b2a934b025b3a6552696059549805dad9d0dfdb7b4937f6a1149bdac845237f6bf768738d95491ce332b274e48cac9805dd2c0a0176cac9a58132b24738c25a62c7709698dfdaba3437f6896996ce9047b5d1a09698dfdb047b37f6c11ecdfdb00bb823dad9d208f66fed12d376b50f40cbf5acbc3afd68f40d942679486d6b1e5207a061c7f0969871fd0acd5ab30e3f8b5fe2fc42d7f92ca471fc10ebf31756abdd1e26fed82291bfb4eedc6fed747889699746825a637f689699cb3c4cfa274c933e84b4ce8f11c7f2e8d16ce86c2d5d1a411ed746900bb823dd2c0a08f6ba34a581655269605047ba5816552696059549a581411ee01779549805dd2c0a017795495b3a655256ce9047b5d1a0e3fbabfbf2bdeafeb4c633131ee6fcc4c37bff3131cd0a4940734286a6ebf2239d6afc8b3131f5cecc4c5ba333131f5cefaf7eb7f45a4df5ce14b30b498e75bdf1f16937d73b3130241c0e07cf6144839b7718137eddc402b7b771120e1ddb7c5bfed0ff16fb57bf4c040bcdd3010907052cd9898ef8f8b49b3130bdf4169366260e75a296616931ceb45a4ddf1f1693662604839f5ce2220d6fe48882ed17f05edf348bebd52112faf782f635e5d6028d794628eea731af2f88f4fba3cd413ee88d79782f4493b4264a908eefa96de50b8bd00cc2e2f77d59c59a908e052ea423cba4aae914827a3efd409e8fbc3d2e3c030f4b1834c3d2c10a90f4b628243d2d8a090f4b628243d2eb3250f4b528bc3d2d8a0977f662825dfd99189655764621f9f591887e7d00006d06b39fbb41ace7eed06b39fb92bece7eed06b39fbb41ac95f6d06b257db41adc54ed06b257db41aa8d06d06ac617b41adc54d8c2f7153630bdc54ed06b7153630bdc54ed06b7153630bdc54d8c2f7153b41a3f1fe0a7df24847a9a7e211ea6012a47a98b01fdfea2c0795063af066600ad059506b3930139ace4cc84ce941dcfe6a72ac84c1bfb108406fec4ed91bfb58c2f6835630bda0d58c2f6835630bda0d0dfd90cec9260bb343a72c8ceff700e2aa95a1a50d437c2ab1b4ccb27f2953977856d4e5f2b7a03f3c77f144c1d26051301af59827ddbbd47c2f7893b2444702f8818571cc3d615c7470bdf79a4358cc274cc51ec2ef4c466a7bd313a95ef4c575c01edd8cddcea8c293226d80a9b437723eb30ddca12e43772a7c20396a9f0eae76a7c30ddc65410989dc197eb1528baba6d426d8ed4fb87fcfcaae1ff28d9098e89a495f0b4a5c57c2fdd149c27f74557c2b65c479655b9c57c2ed1316165b44ce895ed13152813062f8b7fdb9ee5d9f6e7a2a1f12c28a87c9a13f8372685c34595e991ce83232473b894e71b80acd42e977f7a0ba5b4d90a42be69e7a2bf9a7808b1e69e290ab4777a93ad1dd412234775b2e22b5368ee94854566bf16f9810fb8d66042a0568c3ba815a60436e9624985ba599c8d6e969810967f2dc03888db700c5951f700af4c7dc05b805abc946ab6af2374042cd4d5e42c4c18918b130bd742c4c68a51ce1248b60e07d9e515b2048b679d08df79e743a06d6541681b5e74392cdc10764b371df9b5c58e6b6d714cdadb5c579dd9cb79e77761824fe76784d3f9c7c13b66f1f04d3f9c19f7386e067ddd5ce19f74fe7668337a639a0cd5cee683284b85f76d8ffa7f3ac30448b667090d14d5be9888256fa042bfd7934860f5e4ab7d2185a521a8616b66bb3ec0a0bbe5f8ee0fc2d0aa9cbe6c764a15a3aaa5f0add0bdd34aff4f74d1432768cf6568f74d21fec744887fa71a27ec01c68887fad9046261586d5bb76b0bea569ac2fa3ae30ea3d51e02e0ff54a20f7e9323a517e2de1702962448e87e2de421195ad3277130827a37) j + ((PackedSmallAxisBook1.atIndex 255 16 11 4 8 0 0 0xfd8d4171188351ae0563560906a0106d2814da2019b3e021572032ccc05a15842d210409300cea4c0fd868006800 0xc4b08274573f352b1318210d0a06003c3400112e21208a36aaae912aa88e3f89b311eb085c5e535640920095e92686ba6e5545d11d96c0960ae668491756a6008995a1860ade75a7184d65d4390001f36d37cf9be4b913c00c21c896692179c75b45a595510380b733bd56906b16639401184031a6581f5d94502ca15b00d2cdc9c5c0bdb9b6b2aca9a6a3a1990a0260741905c130400d02408018030033190db5cdd5e1edd56a2cfc400e0007033178b0523472cea49883082959cb17fb79a792078c8a17d33461c001780ac04a02000e006c02e01800a004ac8ab223b616448e8000) ((SparseAxisBook1.runIndex 7422 8 12 0x2cd366cd9a6b536cda34fedb5e0c9e6cd9bb5de86cd3faf6e9ad3376ab396cd25a1b77d9ab4e88906cd3efddcf7b4b66dadfb37de84d9b6cf5b34d696cd3e68d9af30db74f9eb7a9bded9a6f4edd37a06cd3628d9a6b43fffad73fede9f469b746cd35adf3ed6cddbeb7f3669bb66edb7a5b34d1ab66bad17cc34fc810fe07e7ff9da30801bf36c0f3f793e69d0c262efe0f5d9f6cd13f4d687f9a10fefd0919b35dfb3ee9bd0ddbecd9b16d78b66fb754cc3589b37d63d92eb71d926dd1b54c6b6ed35a27ea0d0ecdba7cd986366429a91a74d638f66fb357dd3ea7b34dbbba71ad16cd3668fda6b4363dad1b37ff9db3cdbab669b84d9aefeffdfe80ffc6ffd8389eb4f9ff3e70d3fd7b359db96090fed9c6cd1f25d6a3e4103e78d353b3e7c7ec9bcf69d9b39d1b211687e5b887661b84ecfb468d93e37a64bad3e7f86816ed3778db2fb6366893e6ec3d81d9b6cf1a3e1e040ff506769ad0266db654cfa7c5bb6e3dcdc4f01a1099a3b43a84d9acb4cce3dc03e73f36f6fb588a36c9eb7bd0c0684000092c000204ded9e74d6013769fa76f3a1af9a6f44c43d2cd9b6cd1324de07dd350b4213901366fb14eed75b3b34c9a3669adcfdff76a6dfeb7b6292e7b34d61df75d98ba6bbd3fdbea4ecd35b29b36cd3334f68ffde0074fdb931b309382779bd5d987cd1b1ee6c766fb357cd3da1234d6a9924a49cdb6451a64dea491a5e3e632516df2348d9a6f4f820cd5dbe9c1fec5b64bddae3e7c6bb2764435a5dba6cd5b3ec286cfb5c3739fda7371b747cd35a3b34d68993eb11330d1b3669359d9a6fe6613df3b64fdb424c778902181b5071bf8edd206cf383341061fd9827c429e1891ab763f12c134003e039a5dfe7cf5230f4afedf53346b89006ed74ead907b1762933686d7f0cfab6c93b36d4f60fe4a3ec3ede36ebb65fcc35b3b3e9cbd9a694f036d3a3649aded1a4b76cdb58cf7cbb372fdb789b34fbf366bcf96dc5342d92ee0706daddd36de91b24d9234680d8c1a6b6e47bfb0d924cfdb75dec6dc35b7a6b3c0ccdbfdd5f3c86900006eafbbaa75a7edd2f779c93df26bd78fe405fc1b468ddcca6b7e38ff274d6bbf6d3704ed31a303f400ff37a1974934c28000005fed261b0c01b053b30e5a3984f4903182243002be3df21af971a533fc6cdb8cb6bf37fbb76630d090f0067e0002003f3c00c3e805bfe10e0340362696af693c310c00c000036cc35a3e6dad0dda6be6cc20c0d9a6f44693ea1fbc9e899fce1efffef77dfb5a9ffcff8930c04fbb6f68d886f03c88b11ad3100359 0xfacf87f5ef3af1aef0ec8ea3e7ce55e31e05ddedb3d90d6ed4ed2ad02ce0cb6c8ec6cc4ac28c07be3bbab97b6fb4bb1aaf4ad0aaaa88a60a42a209fd9d79b299497294f93390f8e88da8be8978768598378137e77c279877575072f7096e96ca6ab68c66564061c5f55d15b359056b54e5325154fb4d64b449246e44a4213fe3dc3b538b36a34632b3052de2b929a27124f2282041e51cf1b519f17d1551371221070ed0d30b509106403a019000 0xfefdfcfbe2faf9f8f73cf6f5dbf4dbf3f2f1f0efded4dcd5b5ee58edb5afabb7acab4cdf4cd3c9ecc6be4e4cb6c4b64eb34eafa9afa9b34ebbabafab4caa4a4948a5489fa4a39f9a9e449e44a0381f9b1fa097211f23981f98302c2b25351e309b3428254425b425a39a9c2528aaa3a749a39e9d43a648b4aaa64643289938219a214944992124223523212335982f302e2c332d32283127262498233598441f211f989920242f20351e2f302c2f2c2f342b2d2a26322827262a32263522351f233531293133312622981c311c271cbf1cb24eb2b14d48b41cdfebea58e9585958e8e7e3e6e4e5e4e35856c752513ac756c751504e504eb84dba1ce2e1e03bdf3bde3bdcdddc5cd3d4d3d55cdbdad9d8d75dd2d65dd5d4d35cd2cdced1ced0cdcecfc8cfcdcecdcb56cd3a5a3a5acccb3ac9cac9c8573a56bc50c75150c6c3c0b0bdb050c0c353c34fc0c5c4c556c5c453c0b350c750c651395150c0c554bd51c3ad4e56c455c4b6bfc34ec2c0bd51c054adbbc1b0b3b050c0b29e43a0a1972120242522351e30342e2c2b332d2a32293127261c9cb59cb1b8b19caeafaeafae9caf4dacb2b7afac9c4baa4caa4ba54ba54ba5b2abaeabac4c4ba59c1c2522981e3034a125212425222f342c2d2a322927262e333133322831264b4d4ba6a29b9f9b459ba8ba47441f441f9f4745b145b5a8afa845b5b1b7b2b8b5b8b7451f261cbaa248a3b49f47499f4647469a459a45469a9e9c9e9c9e499ea248ba48a3b49f9e9b43a0a199973822981e201f251e449d4399449d9b9938201f2522351e4aa64aa4a7a84849a348a39fb49faa9fa24ca2aa4caa4caaa29fa44aa4a749a6a5a6a8a6499fb49fa39fa348a39f4bba48a248a2489f1ebfbdbf50b54daa4daa4ba84ba84ba8a44aa4a7a6a7a44aa4a7a4a6a4a6a5a6a4a74caaa9aaa9aa4caa4caaa6a4afa4ac4dac4daca44ca94cab4ca4a7479a459c44a3449f449d43a09997212048a249a248a32235baa24746451eb4a3b4a348a3b49fa39fb4a3b49f48a24849a248b4a3b448b448a3b49f1e52bebbb2bdbc4fb2b8acaeafaeacb5a9b7a9a4a9a44ba8a4a5a648a248a548a648a3a1382021209b21972120b4464544431fb41fa3469a9c9da39d43a199389738201fa5ba4846b49fba9f4643979c99979a43a097a044a043999ea0384497384aa3a6b4a248a448b44a48a3a7baa3b49f44459b479a9b9d43209d384438201f51bbb1b7aeabaaa8a9aaa8a9aaa549484aba48a343a2b4baa2a3b443b9adaeb5aeb8afaca9aaa5a6a4a7a9b7b1b7a9b64eb5a94cb49e43b34fb2b14eafb0afab4daba9a5aea5a9a5adac4dabaaa852a94ca8a9a8a5a4a79ea0a64a469c98a59da49d432123a3459ba2489b23981e1c2c332d322e2d302d322931271c2931261c3024302335302e2c3398239824983034331c302e2c332d3229271c31261c312631261c983598302c342c2b2d292b2d291c9b43a0a199971e38211f2522351e28292826272628272629261c28261c459c449d449d9e9d9b439938201f469a479c9a459a459c4647464746479f47469c1f1c469a9c449b9d9ba02425a19725212024251e2f302e22352e342e342e342e2c2831272d2928272c2b2e2b332b332e3327283228322a32282b2d2b2d282c2e2c2e2c272f1e2f1e981e2f302f302f302f1e2f301e981e981e30352e2c2e2c341e349f4645342c3128292831293229312a2d2a2d2a332b332a312c2b2c2b2c2b293229322a322a322931271c2b2d2a3230342d322c293229332d2b2d292827261c273128312831271c2c2b2d2a283228292832282a3228273127261c27261c27261c3127261c231f232298332b2d332d332d302f303430342e232e2c2f232f2c2d31322d32312829283127262732273227262a3126312731272629322932293229261c2322981e2d2a332a332a2d2a1e2d2a982c2b2d1e2d2a332a329822982e342e2c2e2c9822982e2c1e2f1e2e2c2b332d332d332d3247459e229835983598479a9c432598342c2a31342f343130292e2d342d29312223304645309c9da0479720302b2c2b342b2e342e342e2b2c3431271c2f302e2f2e1e342e302e2b2c2b332b332d44389e9d38454338251f251e2c2d2b2d9ba0a1979d38212024221f2225222024352335982c2b2c2b332c332d2a2928312a27292732312831273127262d27261c261c261c261c2a1c273128312831272d2a283127261c261c31261c28271c27261c38252399232523982d22982d1e332d2a32292829282928322d322932292897381f201f211fa11f203820972038201f239825982f222f2e342e2b282f342e2c2b2a323332282731272827282731272631262c332d262e2c2a26342c332d32261e332a312931273127261c261c219721a12197a197219a469a44a19997a19721251f251f2523212325231f25221f2322352f30342f34222f349835981e342234352235342234223435342d43a023303430343034302b232b9823982a302a332aa144a144a1459c242398322f2643474543a197a0979c4647469c9d9ba0973598223598222322982125222322989a9f9a9e9d479c439b439b43479a9930342e262f982f2d342c2d26431f432598301e3038242124251e3033302d2f2a342b2f2b3328219721973821251e332d2a2732272f30292831283128261c958d95898f921d92891c1d96908d9489171a1996191d16151937928c8d8b8e8b891c1b1716151990918e8f8d93921d1b171a19908e8d93921b151b1592898a8c8a94898a8b948b148b8a8c898a148a178e938a898a898a8b1d8b968b8a961b19161a1c1a198a8e8f8d929414918e3719378e141d9517161a15191d1b171d1a19148a1915191b1a191d1b17191d96153795153716171615961b95151d1b961b95161a1537898b898a1c8a1d961d968a1c1d961d968a961b95179695171b17161a9137918a94938c948a898a8f8d93948d93948a3719371519909190918e8f8d8c8a8889888a1d8a881d951b958895888b8914898a1c8a1c8a1d961c961d958a8896951b951615961d961d8b1d1795179017909194148c148e8f92148b1c96198f8d92379537908f8d938c1d961d961d961d961b961b95948d948b161a15199515161519908e8f9390918e931617161a901c16908e918e8f8d93921d961c1d961a15371b9515371d1c1d968c1c961d158c8b1c961d96161a1b1a1d9695161a1519151915378d938d9390918e9316171695161a8f8d8f8d93179517161a17161a9695908f931615161a15371537908d8f8d8e8d1d961c961a908e171995191619378e8d1d1c1d171d171c1d1b171d1c1d1c1d951b951d951d1c1d9695178d938b881615198b888a888b898b89948b8988928c8a148a928c148a8e938a8c8a8c8a8816171690161a19908f938f938e918e93158d148917161537909189889294918f94939294898a148a148b898a8c149214898b898b8992948b8a15378d938c938c928c8d93928c928c16198e918e168e8a928f9237928c898f898a88948b148b8a898a8b8a8c898a9414889037909193908e92948b8992948a8837918e8d93928c378f938d928c14948b948c948b1489888b8a88908e8f8e93908d8c16141714161519371519371915193719371415371537161537908e908e948f948c9415191519921617161a8c908c158c941488909437148c928c14898b899489148b898a88898a888a888a88898a88151a15161716171615939293928c149214898c899289881619171a1937918e928f928d92148c148c14941494148c94148b148b8914898b898a881488148a8b148b8a898a898a888f378f8c928c948a148b898a9294888a888b8988948c948c941488158e8d8e8d938d93929392938d938f8d93928815191a161a198d8f8d938a8b8a1488148c148a88918e158e938e938c8f928c888e918e898b898f8d908d898f8d14898b898e8d898d8c8b898b8a898885848286821885838212826c821318838286136c851183888311131811821287826b813612876b878184813684368618853683888386838883366c186c88136c85868586188618886c856c8411128281888188136c8688866c816c8485188518858486138483101110128210881082118236888688863610876b84836b8613186b18828812828812826b18881885831187861387138218826b6c85848387858711876c886c88136c878411841184831113186c858311876b88866c136c858385836c84838613186c8511188584131886188411888583858483881118851385118818888584118411138584888684116b106c11858685116c8411131883878613861387366b126b36871081108210361018111086186c8483128782128283878210361081108613186c8886136c856c858211828382106c84138584188584118411831113181318861318861386136c111287118711878281106b368136108212826b811081108782878211876b10186c85848311186c84118311888613186c8584118411128287826b128782128287826b11811036108110871287128736103610861386136c85848236128312841236131188841188136c1187828782813612361112181112878218851284121112826c866c8413188584118311828136107b8060807c687b68806668667a796669687a666869687a66686968666869687a666a7c666a7e7b66697c696a7d69106a106a69687a6a106a7a666a7a687a6010607f607e7b797d797c7b7960107e7f697f7d7c7d7f7e107e7c697f606a7c7e107e7c6a7b6a7d686a106a7b687c6a7c687c6a7c7e7c686a69686066607a6080787d786968666860787b807866787d7e7d786968668066786678796979787a66787f607f687f697f60787a7f7a7e7b807e7c797e7c697980787f697f66796668667966687c696879667d697d697e7b697e7c7b7d7a6679687c6869687966797a797a7b7a796660666869687969796678766776750f750f750f750f750f756775760f767576750f75770f770f777567750f750f750f750e760e760e750e750e7767770e0f770e7576750e75766776750e750f750f750f750f750f750f750e727472730d650d650d7464740e7264720d630d640d636572636472647372630d730d72737274720d720d730d730d640d73720d64720d6472647273720d630c700c626163717071616f626f62716f706f706f610c6f70610c6f61700c6f616e0b610b6e0b6e0b0a0b0a6d0a6d006069606960691069606960106010606b6010606c6011606b116b116b606b116b606b116b116b60186a6869686764660e6564626362610d0c615f085f0b5f11601160116011605f3b5e5d5c5b5a5958575655545354535251504f504f4e4d4c4b4a494847454645444338424140213f213e213d3c3b3a39382138212422341c3714360e0d0f0d0c0b082021202120241f241f2407063522353430342b2e2b33322d3228312725231e241f2420241e20212021201e27062c2e2c302f302c2e302e2f2e2c2b1c2d1c2a292a291c2a2d2a2c2b2a282a28292827261c2827261c232523252425232224221e23252324232223221e1f201f211f21201f1e1c1d1b171b171c171b171a161a1519141817161514131210111011100e0f0e0f0e0d0c0d0c0a0b0a080907060807060504030201) j) <<< 17))) i,((fun j : Nat => (PackedSmallAxisBook1.atIndex 3428 256 17 6 34 0 0 0x3faea86598b4c01e88028f1458400f464a55c61b1807a1dcac370d0803d066b55b824401e88a2264c10200f4584e17e071006b59eb2710308035dfd56437d4601ad20fe033e8400c1c25fdc6032006085cc7eaf9140222b9e859804a00000000004a0000 0xf30e78cdfa2a14faccee1e48171bd608fabcb211232d46f576ba63d5cd467f5cfd31998b7b84a4725c559892803b76326d701492a17beb21ddc2024849dca7e20a1561e8804edcf45effba15f74d355349c4e559fd6da949eb5a8ce0dc266c70f041bbfc173758feee69d1818e223380e41554d1b6d75d357ada628c7d38afc30ed39b84bcde5db2765429a69a4a7e9e45dda79f7d5056e25e53b88528133b5a27a3f2d8a050e9760e214a30a39bd1dde6ff740a21dacce91fd65a33e9f2bf8d01471992fd2b099102bb360a3a33b79c4e62a11203420e77d8c438dda32ec769810ba35be792d787bf3ca692a274296672be499507e332b3ac45888d46908420669f270a00f87ec22ec02d00806f0e2a1d5951a706c5c1e981aab0c50465d9e76915b2ea774481e86ab181001c085603a6fc12fd74e60422d91460e7a6cc802bf3ab5407ccaaaf812cd8abf01b0043f0000000000bd2a7b1826151c99074c7b1b01260628f17c760c480f3ea65b1965756d0861eec9c223d63da87872c0af1b5f5545c315644a82d6f1a7f49ef92c3526135f50c8b864d1a1a9c834b861ebbf012a5bdbb308e8b1e152bac68804e0a4f6433451a1408a5f4099b20f4d4870109f0f361e224068471ab0fe727ffa7e78c44c5d9824a12cae8796bc39f1b4a5aec86b1c2d23185f88c1c548dafd51aefd538c5874673815f600a844f6596f7120bba7e043795bcf0eea42c2036c167290bd4d040824f191d106ca3e17817e206d70217f5fac0241927517abcba705690c758141a6ef988eae81e31aa272b0462c2696e12bb938247949619119ffc8f9c5f06a3641a76b69944cec26b61102de5fc4219303b0f086584840b8459610146c718311676c410245a450372f81a50b321a6f42a172239090395e74233d0f410826ace041f295c85005ea1d1c1b0c4fda048f06e080945a9ab07409488017b3613d00d881bbc5482a70a1867cfed857f6592313afa12241549bff209dd661440bdea8e0009c271205273aa8d12ae710200d887d4000000000005a6c6154d5be8f291414986c42d691ce100fb67263c92abc50b6be90442c7710aaa05f3a19075550b61dacbbeb326a98dbd019adc3d16635e30c0ad3132c857afcd4227203f9254ca9bbe08ae53b32a272445b8e98d1acb995ddbdec6d5f3e96cb519e3cff17f2176865d4f8dfb9614638b04f1958da921e2ce9a48dae52d113611e7f3cfddea88bf339454c6d2181dedc2a33ab819a610da05aa249d7bc89bef9eb00004a7aa2c8111d2f3db75704f20e85d3141d9a7840c3b29cef5fdbe71b77a299be90e359922058d322d08bb3d80b5580d9f185778e794e3194dcade665e836f64845ccfdcfef719e053c1df855e2d73fcbcae1c062938d6e2a405a191d349045f88de555b5f34bd65f46c0e759dddd74963d9ab3ed7bf239886c53328e5953ce24264785b3c57e12043b63e6e0a3d881b47c76423f6669810b42fa692bc4f11a32f189a655e03be186dda47769e231c0da0a5dff468179eb49b18e2fce610deb511825d3a45602c0e8e978161c884e556deed603110b54fa75f445220583a95743b89112eaad7a552d68591d28b8604348abff4594fb3119b4c23d52d51bb27eec4636d3d9117abee2c59fc96dbd7693469a5986c468d532b6bc9542dab0ad4f157ae04b9af4e116082766a57571ddc95514915b4f75a6bf5222c5ae545c42ea99668a46775687aaba14a09217c4f6fdcbdd30dcbe9047944c719778a84aa58a8101795253477e51fe5818535c509694bb80a259151fcc745b75bb3094b9b51834f4caf1e518d84c1955ef1dc251e9921ab444ee247d73bb1a4f4b1ff15f929f2006a4863134e5170a88fb433d17d34930d759d20d8ab2a0814944eb1edb5dcf07322f0e81b76b1974670bef9318504396459cf14cc151b36c804d2de301131e0920045b3855a0fb8205f03a80e5e70cfd334f4305f612f0a8c3711826c432bc08d0c75ec1e454b2606414b41c13cc0bad03a31154c09469d260102471b108220b58416c18b0902117add3e854c9c8fadaef533d9950ff8fb43f9123cf0d9b810cc31b9b401d1911cf95ec3013c3b56164df376297395b4dd08e2d3c3c06db96abb36df16261bd020f7f0ac611627b9d0b33ba95fa2a9e010bf28e47627116ec30a41b5c499641326b7e965a04d8452998a3c092eac682c9506560844f3a42b1f49a1e20e8287148f67f07126d33e8c92ffa98b917110aad0a191728c41b113ef1b58c0168c1b9042048a574d81f59098b0d887ce804f24cc980ee29c2635d258b31436a5b089f07965c323443d010cc9b020536d187bcfac1e31bdb37ca8d12a5b9e5d82ba90ab24cbc19392a4f9e88cd73966c78ea88af85277e14f780aea902b34494743b7caab131cf194c18a67f0289bf5f84a056ecbe62721d1b67f5f7107fdf49d807e482c430eeb6ca13bcede706c8ce2e7e55d96ea6d7ddea0c66d17e403759322000000002feb423e17717fbe0b3c3a61a57d2d01e2ad6519554e3279eec37d750e5538945f29f354c11499d5a969e27a92050bbb3e826912091545924a449e32143c4cfdd589b0c860d412b35cef0bbc818ce5fb829c3adfb48b9d67c22b5aafdfe3a355d7d91ea4d4b22891050b78283c829213fa101989eb8d2ea4ecf1cb0c7203700c36da237414bc1ed4896db854c465531d534ad0ec0187a09a3cb4b004ac911173fc46307ff62140dad91200898be8c63d65f4448b36c1d902bdecde65d4b66862dae4308a49df96bbe0d54a7cc72d84ce75a6369d0cf5533e21d93596772c5ac67f09966bf311722e24fb0b1841c591ab13005fa6f945447aee67123976f000c6e53f25437194f5423856678e978859ceebc20fa875deeac852b466ec599bdc4b7ec9e4166062a53e74b570994e5b2537752d20300dc607dcc5a2bd9388c163256086b4aba3155aeb5365ace061a1db8efee22c0a822ce5ba2ae22ae68197f972342578b8b571235d9a3e452eb3d3db9744dd370b9e3a1525b1d43b72afd5e3988b8493db4c8ab9449b8e13cb47ff54fbe12c81038f4a07d2d79b48b7cb7d764d09bc3f327cd9bfb6e16efcfe65376873a01b6008994d94b675f66e2db3db282b1851a34cb784c63d348a6745bae732d6b1729955c049ad0181f646ac874ed34d4b352da66c5d8cca986f4371e18cbb3a75d9045cef18cf6e8643fac7357aeb0b99b14159cc529faee498356d70c6de1439607f995c17c7634e00cb44d71023f93347e88a75f3304494f1d7bf447a45d8973c1fe09e1cb075924e4d0013873fd7ffebb6c15185cb434a54e4764a2e64c46e8b313c659614cad77a0a1d73dd64e79302aa5e65aeb56317e522abe6c13d48fb6576a3081f0810c0ebd4e7fd29ec33cc21a4b1ccbc8e40d965a10a6643752a5b51604cb0b5671f175f73cd8b5ba8ef45aa84387943a33c7c9f7675a2bf4611945d5081cfa9ae23af5454e37fc9caf848a59329ad22dc64393969227f24aea6e92f563356592cbf549115f90a0d0b141d2ca5a835af3acc51d9f563eae87eadf9ae5b5ce173f8307ee766178e305e4b6ddfb66596d0191adbee0d556e6d34c6b5b72cb8594a667eac8f5965d640655beaf680f97554a7dd1d16f6977e4ea8185711038ba1a5670911cf043bee63829cc990ca0c093824c0f583e92eebc1ef5f6bc2f1d37fdf858ce6e0bf5561b21cf07b984e74af1ff6fcdb2b4b6f9e0f9996e5eab8d72e69c26914959dae4a7ead9779e089ed7a01f635bb69be1347cd85e96ebad456b43370fd3dcb413b1c4647ed50f5cc6f67362f0893507848e99ad8f73d5fcf0b38a5c158fd4da368aea432d47a50c5b5ba8aee0101659b91f4f28c44a95543e3623696dd26bd4b6acd482cf49ac391c2b8a1a83d4d0533ea8f6d11e7f91094e60e280e711bc431348a4bc1358886cc982d00a2eb7226ee05798e9bf2fa0098ad5a1bd5b2a4465588422e853626307b6f4f340b7329efa76ce42ad933f1ffd95180e68d0790812b1f4c493e16dfa06d4a64cfd8fcadc82d05b1f3c7619d91dd49f00d259eafd87fbeab3e476dda989d0aa425ce5c95e48712dbb466729b3482d583e165a5ec178abd13964c65b94a70ae1029531a1283540b6fb098363a962d0b054454e17db8a7f8b32cecbf583a52df2b6371239239a48489b2d7c85549e5cf429ad4ebf1408fddce870bb56646efda8f214c599f5174b936c9275dccd375c85bd1a6b7738cc3ba46933e4c2e2e88741b39c08881d4200b0d9b2f8a8ec3b7c061d2c3b7cf06d5c58d84daea56d8ff70fcee5d3634f6e45d2dcf0b8e17144b16bc3401130bec1b119bdf7536bea7b9b75cec21362e6bed5b5663fb5fcbabc266858b31762b00f86e9574629b0cb585f76f57b146e04cb62eeba3c6c3d710b5ed4fb7b4e43de4121b3101f5e388e0f0a8c354748099dfb85b8bb4db06aac0ccaa1ca8162e16613c0d0a4795facff77f49710ded89481933424cbddfdd57f016ce8bd675375324bbd39fa9dcddcdb7cdeeae81167d4a6d2693a1584cca65cc97fe71c6723de862e408c40f1a74ba2b3adc73287554297dbd8c773d4fdea19d9f9e7f4eb1bc53f73a5a8073dd7e9715d20cfe2b1d3ffc187869a22abcdbb3211d784aba6e20209026d99f246b6b64be7686bd3370ea82e2fc748bf841b976a5701cee57ea6d95ae2716ac9271e3322be57d96a37a64c7d4043863d95b9531dbc75bd296549dc817c08f86a0c2dcab4098ca8d48d8d8d699f8ab4e4bc11338b55e46a7994e0f672c98e0c7147115f631b762ba79696057349b92d2255d6cf0492e53691cd6d2c9f4489dae1812c6328599242c52108802d83800000000177652fe8a00b6c64422b65d83624d1991ead47d6083814a74344cb794136e13e5066c154b818fe21bc281111ec0ac75c5500d9c03c97a8b8a88af7ae91250ae52161de234200d446b2585ca4c3da572353dc2f02db71928973fc47e0d307c38439c9813c412520f7bc43bc6d6c6f862f8f58201451209d086c75cec357e8c7c1429695b0379bcfa0363f20a808b7a5980dff0fa906acd584813a25a38a02e86dc49918e8b49852d3d3efea90f382709c13212d3413188cefa2b4eaa862496726e17df7f542ab0d95d2411d770174a982e011223b40050176c8a40637e85c3705281545fe07d0c40a278b7d227743efedc6fec997e6ba7567e63432ff65be040735476ca4f4d1e735845c18c5c453f868411755c9d0615753b11222ac306c67ea20206f6bc0168571f17b1c89204e4e07200579de612cc9580049dc94b9bccaad99769f95192f96f7e8e612dd3918a815e94f833e88e07026b8a6e6bce86c177957815099d7156b9e66a81ffa7a465ad65a004f2b4a8b713059f344740a283becf9b517376a858fc82aabb3cc7a57b5d11ac905c07a8ffd7b3a39b02e3981208df637e5c16a6f9451da08501fe99e0e2ca92eae6528bdf0115893ec8b18284b90860fcbde47bc6da6674f500b36e21e184674e5a57606b1ab55a87cb78479b771641f2211a3c430de453084f3d4d4d8dab36a37d733ace3edd3b2c71063a82f47338f8c38f38184dd6371329e8368f08ea30e4f06f105b37570c8da9c4252674a71708501211b7f8a531f2b7e13399b5c72e86844e2aff2364334fff4e28e59d2d1c5da913212c08e91cb3b9df2e3de74c2d524fad21a64f2711b76db735b2021033be97ab317262c93096d30f09cae0ee08aa95db4b88cdbe43ac0249405defb33e5abddc3dfbaaf44143e18a45087ae6434b74a64912923a4c2710b5483af4203d76bc514e8efcfb36a66c9e3616015e34a3c05633c241a032cceb5d38d5b20744b96122ac5eff80a679e91c9e9826bc38445bc0323e205a0f0d569713e35558121342811a9267ca16a9a4ac22d5d0a7242177072984bead2a9b4731270b78b61fe1cae5302dce423149e3342beeb5342d4378332eadc0ae2a8759f417c3aed619501f941e73e17a1f94a0541c0f23ae14d5a9830ce8dd2d060562540000000025aea76f202283323ec6c87a382fc46023b6ae321aa06aaa32c500062e99edb118591c692976520f2a5280c5255a85bc164fd2a51535579b0fc7227e0a6f90200521a316051a933501608d5808b73c2a09fb46a60f6aa11b129a163e0dc15205087627df000ababc31aa8bca2b44cc0124efeff81e9e67a5186afd33130915341254c45714d61d47134e00f619e2acee1f274c3e1b45971b110847230fcaf7e20c4e34c10887284803db57f608083c5a074c2f85025b3f3b004c5b2008cfb01801b0aae70b921b1307599c2303f5e77662976f77598e710651f254174a8f3f8327e8ad712685bb6025b99e352dd6cae12d2fe0012dc8dd912c6d8be3299f8fbc29c8d24540bcb0ed3e9de06039ae96cf380d81cd3fe03ab03b7d22ea33d1d45a5908cffd362709da41e380815685eea04123c2fe32b6debf24d2de890f0c6d9c24305d071bf4b9ae1370ee8a17a376831316eebd0df5a5600815178804205cbc19bb29f419d483ec094d8b95204d75470c4b6fb70a546cf60ac95cc2077592e0159438c41b720a4c17c7d31e17f23e1a1451d7d413fdf2060341b71e01f7244458ec03b5522c0ff54b6e407144b349c520f563f226c39bb3250a5c0f2462f1e520addf08202b496f45ae3be724ecb6f21d3caf221c9066fc4a814e1e2ded250729d245404616ff3a4554882b44bf3c0724d87b5a24198f0a20bc64ca1d4b0edb1f1842bf540e04bb4b191a8e36f458003668da4c32616af233ff9a8552892da54a62fa5949bc59e4499e179935ed0ef035bead562e56f0d945bd308a43a442c044faec7d362aeddc322438742c745e9a2b3922e4279d1bc7278e488b28c618ed28b73acc2770a5d223ed8f591b9cef23a7723da49d5d8cc29309f9f851169a874f4903eb50462cd34c180aefa75e787fa1738f559a2ed50497ca890482cd66485d00952f4bc98d3d38ed844e3128c0a51f52813d3741ed8d428ad6ae3722e37f3deb44a51742bf0533c6d070379f1fec234d63b915a2b9100bb33dab549053d551b7b7f755fedd3fa4e668c9a2d179ad9cdb33f397fde5678deec5ba81322829a8fcba91748f9d2669b960a93bbf46442e2888d53a3131263866808f383ceada364b7ce02b9133d030d9525b2ea1b17739c8bbaf0a7112e807d3cad0431441933be144be425354ea346a5fb2469988063a9da22432d194243eb037ed36b1e8632ea16f422ce8bec22a0af0152512754d928980d892a4322f8e1594629e0af04c9d3f3dd6844b54476491c3535c80d25c44a539fc2df4dd9f2cc1f7192505d290872222448220741a7d5251f6727a22898bd249017004b6c16ccb443a6a405e81690f7975690a66405e55fc3f64c66ca35a09319e540cd95d671056fe60b92a68561ac6144fd24e444bf37c1331d19914317c25432f710f862a214d962868ad802fc5ffb828a417c926ed6a4f2238f49f1d3899d817039f430f4cde190cdd096b1d44f2621581026a07a0c6041a7001270dd32ee012b0d8ce0d0c53830afc3ba7062fd62e0369a57c20b46c88058edc8102b5a4060266454900da8e15020ba92a003ccbf40000000000c3ffaf201e7431008ba3ad06b8f13e0834cfb7081dbe6f0fddeecc108f490a0db4a61221281cde1fb4f20211abd4700cb2e9d20d9d2ec90c49b3990561186203ff471f03d1bb41019a86860dfb13c601298b280096e82a005e92a60fb03b1606434a09096155ea0134d6f7003188ac002647926edaf1366ea341435a91985857aa1db2799bcd0759c2b3c056c27d144a1fcfa1530a84a049fb74a7458e106d44c5ea43257605d723cba8dc1f94305a1c83245a1881a57a156e0fac14806a9e14979a2e1c052319221c912a1a73ab151994e51d172f30421632a45a11758e397261d4f76e3d035d66d09bf264284f4c6a3755867c49f49270a6e08f670ebc1675a1f56f717bcf536904ce5266790b916316fad2561a1a385981f87a4aba4838496656cf53c8709d42fbe42d40d69fdd35d3264239d3184f3332d0862c17354610072d7942e2441838adc21d36423499362d7d4b34a22a1e309122872fc1ea062cd726ef297ac1c11d58b3f5179e1a4d25d47f3319c834f5126b51d209fd7476087ba4a00fd437b410f40f8a102aaa090fd7e0af06c0e7ab0c681ffd075dcead0da2633b0d44819e0a07e533030d6173308cbb3e258ad42021f88527339d54f62e770ca81d21353b39694cad37fd93f32f17328c26588fc223784c871af8038203c6d16445d36cfb44be929327682b391d5f9108169a196c0cf11c800b51951409a6822b0704286603233db801f2d83300176b59000000007252147b7a9d866b6b2d971f7cb3fe5973ed60af72d0707aa452d9e3a2079d5091aa455f7d30105c77d9a2e77aca0f66741ea1a169d9cbb9644b2a55646987945c6fa2ce5afd3cfb69baf6a55ab3581255f3f71862eeb9b65b739a12632b3b2a5566e8c455574071547c4f1c53f4b0854c56fa43417cc3413d777f923f69edab3935eb3d53e631e042ef4924422e6aed4c1b05354a06dd984418d4ea38fc224053efd6b6526acbf94e0faa905380d0fa543dd8cf38d0ea8436f64f244d1ea74b4cb3a6cd3783273e230f58fa228b34b980faa4b8583a33ba571e7ac456cfd4ab3db18a863d820dda3d42c7ce3d2329be3d135b693c853a3d3c365dc23b8920be3b3a7dfe3b0b59f73aad22f13742a14a38e72d9938898bdc3935479839e1583a384b2e9e37de276336885e6a3e00bd453df0e5893dd1354b29c63b9655ec4b472971b82555d9b93149075d241f71e8503e7d852e24bcd31b1ca8d9f78f1fd7d89138e1f08eba11137a5bc1e99d33940796afe0ce5e7eae8354970f3f4b26a7ae17f31f1e41048d9a03c2d47001f8d6aa830f8675a74a90419ce3b89982a1096e7aa5d256808f3cbe9a37d907a82036c7a479502f98ffb6158d2db9ae8690e28480f0d20e749fceb94e13b20351cfa5754d0010df550dc0eb5315c52752f10b0c6a5ee5d15937241152b8780e5357ca5e5661d5c650755c7348322b32aa99d4ff9e4bc6f292e7cf3d8aee4e94a89de5e598e5ad4c839be42386d3ad3e88c3d5d98605b03ba6d07792a1124f6b7805fd283f0152263b2ac61f34f9f68b3414360002e778514a78fe354134cc3c394936eb37b941082dc8b19424074f2a8590c95e630f66c48323ebd15c28c2bf4bb0557346f87ba73dae3501709c8a306cfef9cb605a82c8600fbcc75a646fa4478c71c53d723a8f28dee9f425b5e96b3afba38021c0bada42dbc6e8420899f41fe3675036eb2d5e4103c8a52ad726dc291535d410ce1f4e10384b017559b3617348323a6e087f406d16729c5a2d1a81477fbadd2865248e9832d5e193ee33168f599d7e904dd05e8f0c54987fadb38fb66afdc5b50054218b8e9a8c8b4f1fcd8ae56de288acfa4c8897fe7081b802fe88442103811bdeb986f579dc8516be0a7813a46f7775296f763e31fb7592947d5fe75edd2aea58f25f8db29a322d95c3717532a51f6f3c2175524f496f8bd1fd69c9d1e23fca34d53f0d41582abd045c15b9175b5d79de715554271d6cd002ef70e44fcb577396474dcba9e54b4f5bfa4531e7f922b6ffaf1abd6bc42dd237d7361167850b81e411742b27ca656383ce5de8228a5a40013750fb272b4797823d415f4aab3b2cc25236bbca8034cd71162f57d4b829e2a05f27af6fd46fda106a65fc50235c1d1b77523faf584aca4940411b2d843795c0862e30fa0f24fd0d686573c417649560724d7d351320f16d13082996361d4aa6b3181fa62405e7822f1922ebbe1171a4050cd5a161029222b71bf882a409dd20e112d53dee5eba9e4837b9312d2586274b026c150b0935636c08904835052fa8206cafedb20ef39ef769f51d1365330a7a5a7a229a73caa74c54184bb74bf2beed33d029172f5d0e93299256f623bb9ac61f8dd5cb19fbeefb3d2bb9f33ba2334549f86618451ea7e943d5e648349a4f216e6ddec36382a2a95c423602586f2a40531e363350a6478c68909e035dcd2f8c5129bd314b9422351382f2f400541ac94cfb98f8682939f0552e68e86ec3de5e662d792e5d87712649552f666fa21ff8696a9a9a50ec8df4630508a84f19ea2f4c4085f95c45ae675803f50d56b37aa066d297c061eaa576718939326b6c608d663ac92a5f74953b59e3433954e915c550f02c6b459d94bf0bccaa4008a9f2af745cb8d0702a0ae4717d63806c2a251e7574bf257046200d6c966b167210bf3f6e6fc3336ba11ece6b20c938661051676108c7486a21eee062f34b4a5ee96d0a5c0a2817682eeca85c5d81645762df44525a09054624228a3bde331001caf7a819782f8924efdb091cc56095194e975a049ec21f074b4e2d303bb6bd2a1e627425a8c1661a16c1402c32c6182672f08f1510ed4f466de1334a76db8245ba098f4426e82c4e1574fe49c9c0ad3d9743813bebe0b736a223433371e10e2d75723d1ae8bc420000000009faad9e6ebb1d2b028045656f671a95673d4ec2619184bd605f6e3e611313ed6094d8826132ab476055cd115fcc04600f29a24d10b723220ffb5df70a77af2873742aab724ad9416f394d8a73abecee6c9e60e66dc41e926da5efd2639d4d4402b2632d694986c760a0817668d753e9603160ab5856aea9500ec6f04c5f17506a253d6372094335716cd31168f40d8b70606cf70e4795da6de7a3d86db96f0e60ed4ae55cc92b0a5bc6565d40c7130f3b3815a71826a0901c1eed32368accbf311c931122cc070e14d7e9c373cc535f69b4a12348bd49d558c6dc069ab1181106f1b2c9ce10195b8dab4b10dfe9961ee861c73040f7b1510d661e87331120d1fd552ee0d5d3cdcd5a067a655de2b6e57b43ed52350dd1d08009a01d3fdf3db60d663b3e85cc50eb8f7721fe9914ad6d79959bb7dca7f9274d3c69648a52b112edc9c116ca611698d335599f62cceca03d396c8c6a1072e8b4120ae1f2123e1b80741ee612f19669466d06ebce98d7d4e246a0a173df57c098bc7aa510f163f04c17a7b53f500e314f211aa47010af318d9f548ba59e98895d7d01da9b7ed81b8ced6ec5607a78f83a33c03472f020e90ddc99ca199be6ffb67b8b8714920cff8c729c52d7c728af66e5c9e1c2acd3b8dd0ff651c036f80b654e59beb01a54cd26ad6b5a2d825338f88025f16108b5d1c0504dbab570bb65bfac6caa937322fdca0d9c6e72d0f52185066eeda13fd37ebedf5b2e1a3b1b1967eedd78d4ecf0e7f419d17d1eb05b20fa5d11d4c1adabb3ab426a42d283909214addb443946ae7d72894e0b23b3808f4ddc434a9a64c8490fbb20c9331d59b290272d47b767890de9d06f58cb2b15a62ef715ada3526d6ba0acd6cf1ee4b554e5231a6854d7b7333b736987e3acd0f67b199f3f63d8b412f2015d202052b0657b9bb8bea67608a063a9fd07f757e8181dae0a4d075bc233aa7393b4767e78306cc4cd8c98067e4f2fd288193ead49b55fb874c15631e442af626eed27e6eb299771d292cb0c8b21e2ad51bac1007b5343a234c0edbc79570d31128579b05652c765cc815df5f5a8d5dde8e439f5e2aa8cbf9b75e7b28c40556bc31635eb25351797392814633e0631d3c205af91a2cab50b81df2d92d4bff6f7aed9adc2f6a63b5f3276b6b35634ecc10ca5b84348e7bb7d571ade6f7e06f860c0bddd4de438b6145aed22a6d0f25c6daadd234a57bd5b2b975d0560de4ff99ead8a0ac5bbb094bb78ad3f836ba879d6d3dcf5efa08f26c33245b385e1ea569afbb867ea11c80b52e3412c0960bdcda930cf1531974ac645bcc368c3e0b9117997ffa06f41a544d7d97e8327b6ce13329dc2544f9cc0a495d7188ab9f8e05f7dd707bda46dcbb8015e9f1ab7ab2ef780304372499da2f733ba30a131244b41b4a6cce3410ddbd6968198c1db00705edf6ad61c96b446445bb7a6f3dad39a9b942ba7736322f0293ab4031f5991476e94f5e171605cd49b3a9d42d6ae095c6cbd53cd124292a9cc01af415392f606a3e720288c31f0f8e2eeeea0dccceaf619fa412bb308714981f9d3882baf54fca75995ce7066f06b4a07f6e5febd8b98eebe8ae6b1d825c4850a3d471b9056da9868390b5fd800000001cd0e2924428c8b846fd2ed05c568fb2ec707c684382cf070904840dedb2cc119a27e42a7abd7c259b3e71d63684e30eebe005becb4acadf23a80b6937860b2a701734c31a5e1fd60abaed043415290bc2e9657e2f502174b99b1b8e0c5c531386a54a6ad91fc3b1ca038fc0336100f1a6b5d0df2b520abb4b61257f72b0daf0d69e79d6d14ee93b90e8a29671299930fb6f80906212e09f5ecdb766147fe4257019b41839e670302bf6831cdcdd643a23c286fcecc386494e2b04b966a20951ad0c637356d9e488b0412314f2212685a10d443c54127470378995d5bd0888e93de1cd27ba5380a4a7d5ef346e2a5f7391190a7a1812148016a251a0238b87ad05082921991ca820b12301513697ca5d73cde734dccc2f5d0800789f8bbbbd08f95bcc3f2830760c8043494f7f4f56d0079ba282bfcb3dadb66474e602d494dd1dd10c69beb34cca8f668f0ade4ddbc19617ab6a871fa2fa584d1394f0463e7288d1f793d0b19476a0ba6dbec0283956be98e6687c5291a0e0cc988d86ab61438b481e550ff8fac9a0fd59e11d34d3ac9e627c396a4f4e6f24666eced8d61ddf984f2af31028d38e77f2e4144b4051440d4495f8909d1eaf3a223cc37e24b0ec4b59bcdd6af292c73c25391aa8c9b8b15b8de7e9b134e0eb126e6bb2bc7c6ea1e8e3f5f5d5dcfc5428a95fc9436212ae8594ccf2fcba5a99bc4a973320cc5213dc673b138203ae664cfe0fcd4f60a2906f9a21303e273e4600093a03e3d0ab95c9327631d09be94a191dc2c05bad9a1475fa6f9310ccae33d1a935aa333008273fc00000001f3464cb1660860c89b392ea73af70d90af73621af950f9254997302ce24d803e8af8a9863283c279b78083cb245e85404bf905edf2e305c6ac720485ac9c2ee75df04b528b605c5633c0b9644200e28fa385d1fa6109c0bb7004850cf802639f650087bc39f71c7bd3e1cc8f29713585d60a1a13a36b424167cafc5ec92c1f1ddd334c9bd8fe9ad658c20bac8363aacf37bcb09ab94cc09d248d05351f86225d3c8d44a3c3a04931f042519de37b1cecc3b4430ee83247deb29cead9413a24151360ea25d076b4fea9aec993a1d46ae1e696785f95197f3959ebf0924b4a9c5b149369d328c2ad7090ca0818b02406c957d8ebae8a2bda150470fd69e2e6e3e3a848584727a7c7c98fe65d1a1876b525d5b01258bde488a4d989c144f27b03c8c07c8632f8844a1495ff12ae5b87223dd0b6411504887bd97a391f93637204e8e783890ae186cb7a7110b5c1281e34275629c803b427191bf91c474f721d0fec2142e61800deffb98ef4c5b6250211d03480f77c32f92cd84adf4fc10173fd41e228a4c3746d8f831bf1870218338a01bcd6f234d0a222f8798bf3c7b6b2078bb9bcd052f21b1cdc27cd38b090a860740f1cbaa2008831d57d8285233982e46ec244220a280104c06d77e19f1b6db3651254361b7b619b22645c3394a45a4a21cb6f61ebab6e00cfe568fe24a56cb270396b1d347b645c82aba360c0168c25c1ca89f8f485895f78397ea6ddbe891b580b7e3c167d7a0020c5793e28ec7b2c239e7a799b0e7a2081c478eb52df7e02a59379e7dba7768728e374654083746d30627d87b8257d04ce7c855f8b757e2bad1f7d1d555a7905ae18745d5091a225df71ab161300a669f79c9c2a813a82d862c47e6552e278bd229b5e63e9855478aad463b3272971987db3667433eb560f3b9e8ca6d2408c9598d68967fb8da06decb38bb612ed8a20e7b98868d1c48857d770787fc6ef84f255be84d9293d757d473370410a595358ccfb8eae0631894a30c760e3935a82faec69935195397deaa8f05c8bc1858536d2a77dea41326411971e5e456e3e60c323c45c022d3e8755f73681cf21e95bdad5257d7449a76e64e078605618a65a24fee6608a0e1d55baf2985466c0435a71a261592ff0d153489e4853127689530c87835307a59d3367145c2da7852f4c1c388e41091661343ff8572906f92416af09f01d5f06963ac041d639ea708746cb9bf63ee35b922c3682d64bae7c0b45d3b0863cf28f1d342534b02709824025489dfa4edc569547a1c4b642a25c35408f0dde22f3df832286a8441372926b2004747918d52dd30f059ed60cd5bceb08f9644920fbe7c41f63862017d76af1107031021a8f24632e4e3d1f092cc8960407435b020c22fe2ee77837016b4c0c4b5b9b9240fc72de36cc8b854ff5ab4648ffd32350b576df520e32ff4fe6a4292cdadd0a000000004302b13a5079df5e44e5da103b90be9e3c9bd1604ba0ce2e499df48d42e120ba41157019524aca135030814e3ae3abcb3623599a38ce6e0631aefccd273266421ca3b6ca12be21e751ba99c54ffee81e4673f0e7494e8ab1509b39dc4924c7613cfe2648086a0edc3d0005b92f678c8c30099dad3fa2a0c243596479353aec4e4cae0cb54b7072c3478998c9439c59482f486cae28a7a87724f4b3df1ca95c3e1193940851969503517336e0502e379824becede13ea219c4f22529151ec15034d0938fc001e42d21abba3412fc79a7929ff68054cbdc46d4616a3773ff0ce6c3e5278d95224336d222ef07f52f8627f5285ec981d3f34d613b522ce529ddf0c42746b693714d02c2d284f1326c908fd1b1a08531934c0a84dc3cbc247781634182fd501474958da4224b13513601d3f3bec32b9357bbd9e2f3850dc290ac8793358fc082786c6063d778c2b51cca0e24ecc5e7445e0383d39828a92319a2698308ccad926873abe2494f55831bfd3ae288e2370461a75313e78c7e53c524a1439fea310359ecf5a2cfe5881237d2fbc1876ed58523f967151a47e6f505a47624f3b6ffa4db035dc462504113c2c954136c65d3a36f98d7435f39dc8609d7888f314db01aaf15ee2ddf4e459acfa02f2342af0e218ebab3f8c179475da33c6d93a7366113a7bdb761ed2c918640a33b5746ca0e1055231b749b3a82cef80e478a5d973a98ecbad3517268073e78b548752d5c7d775d4da3c04a941d0211706fe2e564b950368fc32354f467c94f88010207faee4d22e293c76bcdf22d07cc7e5aeb4fc9cb5f901d6c3ca089493c5dfa82fc3b94c1f831c6834760ca53d567932f22008fe573c0043d28a703286ffa64c42df361cceb178e0a392efc6a76dacbc22725dbfe9f912bff750978f16d78e97e5cf455cb39d54409523a7b590d2e83371f6391cc410a61504eef578026a1af219dc32c01215d0aa502b80742edfe72c4055e764e13cc929712933804399d5ccaefc178833773ceefaece19ca0d93ab9f2e6f47ad8986711a9f490e1bfc8ae3415753978cc0c5396e9e815ed39e8bc44a1e9cf7c3331cfba3ba24babaed46ce1b29e9955b524ef3f3deeda62abcd6fe816faf5050de5f9ac54c4acb5acd3de482db9e2ca04fc9de00000000401a60d1958fcad0de28bf9e09f02b8b7f8935f6d5f69b8d30027b99ed84cc29f3908468919864b981deb97a05bef2e58f0118cede4b721de187228f3f1ad11e20919eaf908728ae4152084e9fbd1026fda9dfe7d9f2016ae96003d536bf3b75b67c48a7f8a42a3b6cfeb150e1dc591653d6f280ea2f235713949c4e9f480331392b668657e5ad3c62d71a6131cd17511a661820a0bda600c3e869a27f65c527f822605c3b4d2489a8d000c12b3831183f76e77607ca4dc612f414e5497e4c76e08c7939cb1c9d3207e42deb5c07bedbd5ee37a0a759d2b4ba2e5427a85bd5c3110596644deb6f9aab15cab365446d60ac06ae1b571106e5293e3132a5132d55377401d243119e7c6b3c7da8808f314fa2f7401ce29bb0b75dd38e730fc9bcd968e6ad913c946b20aa4e05528e474a4986d4d003123b969870da2ca9c578574e6abcf9dc15c173fb69c42552aa86fa08fe502aef0f1ee2f29c30ee92fa5520f2f47ba1ddaa8f2d47a1982700c2fb3675c1248b9286594c8810d813ec05f905811d6db0da47690cd36d188280f51b234359f7fdccc166bf8facc3bd3cf6f7763c9713340f58368801e9c26e2e09291988351ab2ac951d2ee8ea2ab04cebbd8da921121c070510ce7e8fd2c29537289cfd9c35b07c88a8474f952e6751cde931eaea7b974f837d77a9c7649e2eca6b680008eaf96b3fc151ea9f1beaf60fa805429ef485d461c5dbe6f083368c514876c3b06bcd7634a19a8f379cdd8f3b3a9a7f4b7a444494a6e5bfa92a26a770453e84f2f27d72570b2e089fc22fd8cd5b9f79e88663336a49ba6723580f685ba57ca03c2fd2ddba266ebc4047f185483f1d2a9e270e639e0de0a06c6d82c84960089da9d4b4a33ced7aeeccb2c379fb55f9c2795615ef7da0bbfe1d18d0b66d989ceead38c69dfc92a6ea8d0ff76e1da8163ccbf7b8ac2dfa49224de799278d9a0c106be32efa1bede138fb58ec9e0dc107606e052305cdb0ded40abc047c2db885b2bb75fe24eb4592637a8f540adde7461f0ad614ed8d517776cc8c23639bf94324ccfd9bb0bcc6f1c48c9d43201a4798176de8b5652d1fa2310bd6094f5cfc1071dbff60f8fb009860edfb7cd0fd6ac6418d598a2cbcd5c6d32cbd870cabd62bc90af74973add575778de35e5c6d471d3cbcbd35addda6ab7fcd97b312fca0b2b28d7e6a01fbfc31a94df96259ed9b6b86ccb41d37cb673da78dc06602bcbec8dcbdc32bc4ad7983617cd55a9ffdc5e73a9db5f741dba3536b8b38da0119d1d671da9f3b9869def76c69794ee248b0054d28abd0605c2128e5ab8f7e340b8bcb70d918303139049e41ab62f7c439b4fd5c28b0e2755c5ebf551956390ad8cc1daeed1db18bec1bd52c0c0861502becd4712be348697b4f24ba98f436168964ba02e8b7eae6b8a9f6c9fbe0fdc8fa4dd84fbaa5b8aa291d1cba6914b14d4b00ddaba9bf1098fb884a776b8f42142b0e3b36c9b1884a4a7360664ad015effac83c0b8a6b63ba5d490fb2ec83586ccd4b13535d1922936d4816f3dd0695656bc484bef9f948e639627fac888c137dbbd8ecdfbaca04d8cb68b2f5ca3cffe70b7761f6bcbb538d2be074cbfb2e8ef33c267b64ac0ab7b9dc014de96be5cd03dd33aefbcc97da491bc3abf22d53f84b2d0b5adcfcc15f2eac76b526bc2bb7aafa71fd5c78e718df5a5384b99a41d3ed4d0d01c99babf5ef9b56f39e3a355653ca263706f8e9664b091810a3dc95cc96fa6293ddc9088866e98c476a9ba351416b860c007bde4f045bb1ec825b94b117ba44703828f8fa4b78d9cc5f28899dd778014a79568b5b96b6d5b413382b44ad979b633ab6a6e00916c1d3fd275799366727665a2623c17ea7ed0496968129dfe6e3ce70c6b3f9ddd6e30f808678e095e5d9d8b8b5be7a8b75df572db5cbf816b7e4297db70edc21270b60f5476ea777b765585545f16ce906c342bb86319ee2262fef2b66bc759017eacbbd169a93b4d61f39def5d7aa3a178280d097b2cef4b7a2bb6837c2dc0be792a15eb651442166409d3e85afae86f43acf2153b9e945e46fc60f959eb0785560933324d8850ed431e14935aed252c376bccaf50b9e42c5a06664f58ffa579444960c531908aea47ae95de3c4507f93b2939133656281e343cee2434154c6b47071336440bd90833284dac4e2a1c3c4c0045154d1570db4aea983d3536028f32f404de2d40a9e72c8a38c71a19fd6204f1b1bd207310592aac74640dcb387a241a3f5e21225fcb124c75931c7868d91c4dd55e0099b9320000000010eb99c75889c95da38446c5087222990b977112791cbc0889e00d54439a80f3c23dd9f70311eb5f16488f2ae1adc45c381872223b57dc210b56b13d885212c140428f72d0420875afcc10b0d0ee0883240b3304130313c620f4a36f110419b99d881b91f634401f7534e200a68c040f58c292887a6d2e5685c16cef9430535f7651a1a425660c5d21cefc68cfe01862ff0bc20517eb75bd48b65df0df85bd980b902d6321cab1538c0bdc0a904deffc55f13f6dc282b3e12d13b667ad389d0093e6448f1f600824517cf4112b47c56088b2b21e084361fecf0218b209bd0ef6e3c4b081337296c65a71ad342c0f63fd50e54c82ac96e900a538b56aa679459d87817c2c83835c3960c4e0278aec2c30b4575c80d0f2b505e99e157a6b2dc0aa6e3b7fe54847812f29a2ab8e914a9ba44d4a53d572ce5207f715628b64abb7943528a0449e88c365e4f323f48527588e53e938f39a9e09876e33884b609170f257a2c7cf92861ad3349287e5c1e4873c166323ca83ceb11d751ec888db529e8446234026822b8b50131100fe4d9961c91d2d89ab373fb545a4f824c1ff173da84ed7b344066c3909fe3320d9f3d716ec6e4018aa3b173a652520be2b21fb23edc90fd001ad487a8613b643f1b928121ed7efd310f47b2ed88440447fe409b3869c1e8c6df910e780b80dc6d9e22b4e306b47f5a1402232328a76f76b284aa26f42c22b70ceb5101df5259077955fc20872eaa9ba43b91010e21d6e60ab10edb3b56c873326c2a438330aae21a04739b90d98e13ec863f0f37642fc82edc0dd62c148109317aec08433af64840ffe22b6205476c489011f0cb887fd09aa823f81346171f61c12ad8fc702fed47d66d00d23e30d387a1ee80ee6610b557da24854bcd7ea427b16fb021a4b2b7810db391b74864c3d46843a94c1ad21dfea8b690f2c8894487691b9044387a8fa920ac1e37a0f5b07d0f880f4251f4412de4303206c17fc990331567148247b6d1640689ae6b200cdda918fed5c6db07ea24aea63ef98a9251f758a1490f995811807a0d707e43f47f42202007247418feb0503747de0fee0a3ee0420071f2e4a6a70f815ba64c7b443c8c43d3d5492a1efe65e280f66693dd07a6a09b8042aa334ed2180703ae10b66d538884feb64be4318f280221284cf731060ba125c8590c5c0a42f3ca5bf214c8300c909b93cc708476f4152435f8e38321cde8d1590df1f7c7c877b2663043cd655de21d92684c10fa27b17087ccb14c843e412d5221ec5ca6e10eed45e7087499a342433e5932120be654250f370627187949c474e3bf7c98be1e14ffdce8f34fc223c784117ac63ba1186bf1db8de44e0ec5d4992875cc8f60c3a913cf951d30bf43d8db0cbd69869418a8063b996d2b71d872f44d0ea27e5e946de83303036ea83c171a66992630d3170b7d064ef3f25632a45f1df194df90ed0c1829f16460b2a19f830366d61614ea3e78a8a7369b274535e9dc1027ddcdf7413ffd5ffe89fec4cd9c4a9af98f2252d3a34012a3f379588a5da1f58456819d7a22b027b31100f0964c880e7063244069ed0bc1de39f4f70ee5ba01006e52a15343bc120bae1baafafcf0dd40d16406a4908783065755d2f21ea2fbd17946e90fb3544a5678180d6094c2000000000) ((PackedSmallAxisBook1.atIndex 7422 16 16 4 12 0 0 PackedRepeatAxisBook1.p0 PackedRepeatAxisBook1.p1) j))) i,((fun j : Nat => entry 5 0x4a74845cf6356aca500 ((PackedSmallAxisBook1.atIndex 7422 32 15 3 4 0 0 0x4108010c1e0590581240e04303011c060a7000293fc0a6fd829bf00a6fa825be4058f7021bd6048f3815bc8048f001dbba048ec8113ae094ea811ba4046e7815b980a2e5811b90048e2010b86042e1010b82042e0010b7e044de811b74072dc81536e054da81cb68046d881535e0a6d6021b52086d3029b460a6d0029b3a086cd021330084cb012324086c7816316046c4012308042c1810b04042c08152fe044be8112f6080bd81d2f2074bb815ae8044b90142e4054b8020ade082b7021ad6086b4021aca082b2021ac2082b0020abe074ae8192b6046ac0122a80b4a9029a9e0a6a6029a920b0a4828a900a4a30292880a6a0829a7c0a29e8292760c49c82926e0849a8212660849882525e06696012250086928162420468f0122340568b81122a04888828a200a28782921a0a685025210094830122040567f8159f80467c8289f00a47b0121e4044780159da046750119ce0847281d1c60467002c1c00b46f0299b60a66c02d1ac0466981219e056660159920466302098a082620119820845f8299780a65c82196c0845a019164048570299560a65402194a0a6510291400a64e8299340a44c0281300a64a8299240c4480121180a245829910096428121020663f0288fa0483c8118ec066398288e40a0390298de0c4368120d2046330198c6066300288be0842e8288b80a02e0288b60a62c0298aa0a6290310a004826031094048230120840461f8298780c41d01206c0481901a05c086158258500a61280e0420a21001183a0840d8118300660a8288280460881581c0460581181004403011008034010088020200080800202000808002012000040000100000400001000004000010000040000100000400001000004000010000040000 0x3e05555556555666665566659996665598a9996aaaa999900000000110111111118f0ff8c124924920000803ffffffefb60092480000241249192480108a5555042555555524924924a00000002489a71a86089000000000000000020048000000000349348012249236b8d96d128a0822da480091545544444959099944444446554554446c924b5a4996824965936db6a44444a81111111111111232120000023db75dadb6edb76d6ebada00101100000144444011114468444666668e3775df52493692492492093332245424448111111111111110101000503ff77d51001ff000000000000000b6db6db6db6db6db6d3493400052482db2dd24924800031c4c00036dedb6db6db6badb6d03ffff00fb7ff5fffdb6dbffb6d6da2d40404474757666766666688111111111fa20f8fffffffff1ffc41001ffd744780ffe0fff550000017c0c00c00000006db92492492491c6dc06000e83ea8a002002a2a880800aaaa8aaffffffffffbe082c920b909249249049249248000000000000003f4d26936e3524004820911921d9a4964d35965b68000db8e39000000086dc4936d269a4db24924909249b6934d200412490489249a4926938e38208d271b8dc10c6e38e48636000404934924d36c34ac89a6da6dbecc0c00e1040440045542fc0c00d5555557333111311111333333313033376a6c92c1b0f32db6c36dbc4924944414412121101111493433433444143b68ac30ecb6cb2555589a69b313244aa8881111111101111111111100c000001ffffb06000000fff000000002aaaaaa8dd55fd5550010000015514004005555f554500000159010010000018808008004104a3692492492492492492ffdd5d55d51001f5000000002fffffff0e0003effe0003a0200001241249000009248005b5b7400050000000001400000000030c30036dd00100000001400fbf249205a0000024920924920885c07ff077c05013a9aaaaa9555140a6ffffffb303fcfccc4adb636d96c924b00004104b1111111111111111111010111344997700000000000015fd4d449a4532cb4924a48a08227180180006a0800800020000000022449249249249249249ffe2f9ff550115500aababbacfaaaaa0000003334944926db6dc9246db6c361b70492412090000020811a00000000003540015502eaabbaf56aa400820804896eaa9555555004155afffcffff3ccfefc0c00f303003c0cf3cf000443efc0c44d00000080000000006db6eb6db6c80030000002032551115111015000000000005576777adb249ad964964925b000001b6366636366663666965566656664652065a68a5abb6dac30e80000000056a7474547454547676777644454668643238cb7243228a474a200951800000b70300310101000001326aa8880000000033222ffffc01ffc000000000000000000fff40000000000000145124248dbccf0000abc000000000aaaaaaaaaaaa56666668800010110000011111111333149431251249441040001492482404a31b71c90c6db6db6db925b6d4105649fffffffffff80000000000404377d55555c6666666aaaaa88898666668888880000000015014557f5750024104000124db71b9248d26db6db6dc6db6d9249649248209724924924924924925b6d00043f3c00000f0055596aaaaa6aaaa8b6daaa682b67ffffffffffff00000000fc00000f90930924c49249a4924800000000000000000001248db618aba9955400000000fffdb6ffedb6db6c00000000668888000000003313333333331111134924924924800000000943125124944924924925104004920d924924925db2492492492427c08a0be077dffcb2db0a414000000004924924000000000fffffff2492492492498200200088492492498492490410000412494b600000000000024865b6dbffffffffffffc000ababb8f3afffff3f5555303035547aaaaa9a9996969966660000000c92000000041040001232492492492492492492496db6db6db6d86db0db76aa926000180000208246000000000000000c0000000000000082002000080000000091b4d49100004a2002000092e02002000002800000000000049a4926dc6924e341b0d20000041248000000008008195000100002889a9a98999888888888888888011377ffc0000800000002492000000000000024926db4926480002049244966999011111133313333355553130355b6db6db55a9a09256db6c9240000101066666666aaaaaa95353335333335000124b2c376496d92cb25b554d00d2492493b6db6d92db6c92c003ff80071860001b69a6da00009c61a44056a599404110088801131333333333332322313132252b148cb6e104900006492492449249a6dab6ab6b6db6db61b6db64001bb6db2c924b25b6c147ffffffbfffbbafcfffeea827ff00000000f800000010000082041040401248000000000000000009244936d38e352411c61b49a49a51b9199aa91000664548aaaaa88888880000111777666a88999004001900800001088aaaaaaaaaaaaaaaa777a66666aa0112022011222666667777766a822253551049a9a4d2aadb6ffe59fcf3f249249249249000000020820aaa56025900000008812211125553555252325333135500000000110111111100000115a5a477a45232855555525255833300030101033222080001b249db668e48a65a5b2c6d249249209124924a24b6db8dc1246e38e49236db61bbbbbba999a999900000000122188877788000000db6db6db73ca5d87b6b26db6aaacffeeebffbaaac0020924826ff5ded22bfb6a21d55db6db53495b6db2496dca501000db6db6db0245b68a6d6930d46db6e090c9249238e36dc6dba69268000b6d55b65db2c964965924964b24924048009052910156a858a7fea9bf7a914544555555a695955955540000e0000000ffffffc0) j))) i,((fun j : Nat => (fun i : Nat => (SparseAxisBook1.read 15 0x16082e106740d621c143a387d31028215c457091511d622c4495094e12d226184e00a2514b42a405630afd15162ff46bd8ead1e123d9486491301f54465c98594842bd65698ba618b132f66d80dfe9a9936b07228eda1d073f063f0c8179036212043ac8a311ff24ce4c4c9ed11f3245450f899914a22a0e55b4ae994c32a8c5728b0b16a02e105dbcac617632fe0491cf1a9e0e3dea7e50eec1deb3e167d40fe0a04141787990ffa1dcb413483b50b72162444e8f59124a2eb479890a11c9234c498a95d5255a5024b2a9d5140f28635366a8f131626a14e168965296a74653caaa7920c26fd4e6caac13eea7f44fb0a25d4b8aa4e5534a81d58b2bdf5962ad0168dab3359bcb1456632e035c64b5b579ab38e33a46914cc599c435da6d508d592012848468c5c90fae1bf61f10709107b26a05050a33957d2a965738b7d192a1c2038e8b4a162b2c145864acc912d23404754b178a4b155c2d445cc0bcc188032506d00c5415282b44588134827ba4f9497813ee2a44551ca6915502a4256086ac8cf417182f246060daa25b82d386d192de2d345874b7b1947381c7340f0d96592e3c5060a4e153a2a9e48148ac919d2364516c8ed94f72aba38ec7410ee11e583df46880d471b5637486ee90341908394c8479009207e41907020df41c6839cc7589f8c367a7024e129ce63a607644ef29e533d487c4cf8f1f88407882a10a6a188438a887513da39e4804423885a90b91e263cac8750f4f2242495088712b5237a46348d08fdd1f903ff08eb136625f6453c8d391dd2faa6ba1222a36247b4918523b24dc4aa696a519da3ad4b209ab53eaa8b54cc69d553dda9bb542897e9381297953e2acd4de71cce38f07660ddd1e5d3e8078a4fcda0e33fee3bbc7fb0f292ff46b34c27969f33b66e48cee1b934588afcc95c12db263c4d088af9177235a46488e69298276a481c9ef940625364b6495d12fa263a4d009b294b029b65420ab0958f2b785b80a6d14e02bd458e8b46945a25044c189119487270e4f34a04944f292c485091a90dc23e449fc88a91b9218a43188cd10c02182430c8d412a42484498c94491e82442448c88910fa21e244f895690e621dc435086c10c821a45364b9b156e2c585c10bf198bb31904fe49fa93ea33645180a41143d294a5164d49944b283450b89cf116722f245c88bf91812306463c8c410f224fc44ac88b9135271e4e549bd114a27304eb49df1a9438ae7248e699d1b378e75a0edc9e0f3cd07c88aa09af136a25514ccf94e627564f40a03951826864cc09b21378220e4d689a6932c221e4cf498192bd25d84cfc98d9319264c4d1c9a5134c26c64e38ff39de23c3c7054e551ce73b9871c4e489d5c389875e8f601cb13e9c6fe8fdc1c1d3cea7f48ee89c2f3fd8800502520cc3d5e7d2cff5223f434c6f90e339cf23b027700f0b1e463df87e7508d20203c04876105ea13c439089b14c8a451487a95ed2d3a4e546068f611d2a3684dc6a9093f6a8f5545096fd3582432485892d536521da44a87fe0e4ca29b3a388aa101820c93dc088a114122623ad487c916d194b3302688cd1b9a95341a6694ca919ab34386e3ccb4193135186bdccdb1b6937726d70cf1191f32c86668c1117eb318660c4c4a97692f6e6060c5598e121b63b94823108726d04e009b5921a2712640cde89ae137326ef4bad16a535086bf8d959b2c34366accdad95752e345c00ba697b12ba04da89bb156b2ae65ff0d3d98ca313c60fc8cc91ef29c65974c221af4300c61f4d541b7d378a5934b77150c26485d54de52a9d6b4063b8b3f97e430786690cff9ab72e305e28bfe93eb28ec5544acd15e5286a4fc4a5c952e2aee58c8bee9835311c6500cce19f52fb66940bb1176a2fa851f0a5f94c52a6855f8ae095c72c1a5968b7816142cc05bdcd849b14294e534ca7f952a2aac5610ad895de2c705a24b6e17302f0c5e30e701d273a587738f0d1af5366e68c4d7c9b3c280050a4a299220240648f892e927d26004cf89bf13c1276247a49c511ae232647388b2115122f64e049d093d227b251fcf121c5e396675acee69df23ca48130f5a1f193f007fa5059a1ec449a84b4d85218c35a26b30d6a9aea35ec6c1118aa2e03ae67768e691d2336966cd0dbd9bad36706f2ce411c3b38fa6dfce1a1b1736646d48d579abf36bc8b1ccf99a8635426a98d3d1a4834be684ccf59a1e30b8618cc3a98803118624cc209516228845cc8d999cc34ca6888d1d99c733f86564ca4190231e86488cc0189f31c66348c6018f533b0664ccc219b3342a6a0cd56a37b49668a11248237945248add1e2a424482891c528ea58747f28e7119b235547689b311b6a3e248b093412a425b245608b3118c25324a9a970131ca41148ac8f051e7a42e4d0c9a8d39ba37e481e9d6d504a3e748d8910522da46a47a68f7d1ea23ed4842907923da281454c8c6916ea36646d48de913d23964c488945243a5cc4af298e9359270444f289ad345a4c44c9c99d91bfa3bf45708939148228d459e8b553842723426088490e5a16642c687c50fd2220445c88e90862152439c88651132230445a8835097a07540fc830505321c442908741043208943ba887d041222c418a84950bc217942c885950bda1b84486713ce6a19a33ac066e8cf19ec434806a20d711bd93c0a7c24f00a0353e3481c0e7e9f9e3f727f90eec9eda40d465dcc0a996527804f4ca0511e424724aa098d137f273662f8c14183e30806270bd797d0305a62e0c6f999b40e4892d562a57049ee97fd2c4261e4a76974d33826924d969cbd3b4a8bc48ae92952f9a4fe5030ae4953ca4cc58c49cc134aa9b44bd09abd23c24e74e8893d12dba5414c0e99e14cca58b4ca29b253c3a714520aa4314d429cd5260a7214f6a9fc4fa0a149473a8f74f9ea1c94cfa80a51c6a5554dfa9fd4ecea8c152d2a3f54d0a92952e277354c2a9b94eb29b5536ea43547f293c53e8a9ad4732952527ca56d545aa17526ca94d5302a6557eca9a94cdaea85746af1158d2a8c55a0ad2d6adaa5256bebb597712f326434aabd5692b505752af3556eb0676770b809489a949534a9cb92efa7ce5232a625277a85d53349d01467a8324f7e9fa947028595196a40d4cc29b85464d0513e0a8905184a31149529395310ab6950fab2a57a4b25d64c2c0e5200a41d6722c4a58bca61969eafae62b0cabd80e310b5b66b7516f1aec65ddcbc498f02f6364f6c0418413061657ed6d10d8212b444a84290cb21a8420084790aba144435e888d14c2296463c8cdd085a23d4246845508a22ab465e8cf11d9226345528a1d17a224a44ae8ae50d721d1446c8ecd096231c428a8bed093a3ba433a86910d0a1aa45a6906d063a0e641f08009002a0094016803100aa01a404a80a9016a03340d6814102b204b40808169030a0773ffa7ff8dc81be63ce86f9ce4d9ef23a686f60f8f99ed28ea5234a0213e828825128a5517052a286000c0b9b35400090e904920c2462c8e311c1a0e9479c8381072228645788d410c6a14f433e87c11b1a13a474c83590a0224f47028410f951fd13d2e7004fa214e2298e57d8ab797e640aa69b1015980b304a6c00a5895122ace55e0af31676480280e4f069e3b41007f8cfb721b545fa881d17c20c3400c87ecf77202e42e67f6cf8620513a5a846ce95a13944d45f34ad015d72d22588cbb316922d465b74b6716fb2f78603cb83970a2e1e5ca8b9597aa2e5e5cfcbab181d351c6a78d58a44c6bdc64f0e2e19663dd0703d0b024595506ac215c7afb65f94c811a3e2cb85b06b9e57422e13614ac6b5792b3e16356c1c1ae02dc25e6cbfe582d3155661acf09a2334806a4cd73d704af0265dad011a90363f5dd6c46da9bb6c06dcae02dcc4ba7b6ec2e70dc32374472a4e5add64bb427af906fd28625434b489f01342270d554ca7bd52daaea56faafa163cad255222a4d543baea75e4eac89612acd65a6ab6ed6fd2e7d5758b2c0d251a8033a661ccc73195d37c06dc0de69d743c627dc4ec9210745d481250589f303f087088de99c8b39c674ccf3ea66d5bee6d38dc61e5a43809439250a1ee49d29ea140ba88651eca145478294b4ace9970dba9ad747a49b194b3af10655cce8da06b6a16c92dced8b332166ca8df29ac3b63b64f8c82994832bd634ac8759bdb3ac6892d2a5ab037af70e2e7b157bac54574ecf796262c5a58c0b1c9c9cb904723ae76d835b73467a4b991bc13aed75e862f0c9918c232706698d0e9a5337846120c281bd436ca79a911d9eb938e872d4f5e1cc53d087b950db21263e707e69052a5224ebaa0d952b2b2d55c6add4fd6216f43b68b9520724af3d0479f0f661b80370e6f24ded9c183854721ce359dbb3dccaf6d4ebaaba5224a84d552ab2c57f4b3256cca8ae527eb9b14d4a9e85128a925546abf559f2b3ad6c4ae0b5cf49f0d3f7a8114f1694fd3d928454e5a9ee12c225e04ea292a124524cd49dc944925b246543847950d3221a048e09471424af1b54d2ac55554ab2159d2aedd5612b5556b6afdd627ace85b08b62171eae295c9cba5d700aecb644cc7697b83015617ab2a56612d0e5aceb5b16d0adc362cec5958d0320e6536c96d6aaade15a12b42d97c378c6f82e1e9c56b96260bac14d86ab14c62eec9199a4b5746954d671a31b59e62b2c1cda5f334768d4dcd9ab5b5bb6c9ee079cd9aac055dcabc1645acf4559cb1b9649aabf559abc0553f2ad55b8eb88d7652dee30da612cc4b18ad318a63797bdbc53885c66b8d121a5a3c6c78f917f261f4d6c98850b9217c44da9ae922524ec488e93ad2be9f2640c881c507d20f046029bed165a208442e804903e213b46568f1919d22a1454c8abd1eaa6493fcc8344ffaa1e44b727b20e641cd83b747854f349ec64cbe9d656492d756028b9697a3b0426380bbf5874ad125be0b9197f3ad625db4c3dd6f92f3f59aeb3e1708aeb460bcc825567aa7655feaebd5ae2be458d4abf95c2abe558d89f654bc29d03e7a7d4d1a19c02360274e8ea91c0a3db8a7c1638b298604cc4358c8324a65e0c6f97dcb1f56556c08d8862f175ebcbff995b2fbb60c0cc419f6b627667ecefdb4ab7456764d199a93b597674cbd558a4328b632ecb719bab6cc69decf45a8db529684acf51bd638946e86d5c5b33b6ec58bab1a16802dc059e6ba7d6012c15585ab35164a2d0c5c60bb556992ebe5ba4b9d17792ef45d32b93d756aea95d78abd5573ab795406a239549ab895346a3bd48ba83c544e9e5d3cf27ae4f46a05140e26614d686c4cd3c24b14e74a0815fa2f0573f8da11dd9b9137818dd51b6239d47496dfa5c41391f7380fa3db4436bf7520eae5d7d3b6876aeec89d323ab37616b8617102e255b9eb5fd6f6ad1d5a62b2f562dad2b5a68b8b572eb2796518ca9195cb2c365e2ce11784b4d76744bbd5b16b1dd5fd6c381933336668d8da35b43b6b96dd0dc25b64b57770e4dd25bc4b8c56fb8e331c2f3893713add4dc03b8a271a8e425c93394171d8e4a9cb7b917729ce7bdd42b8f37648eab5d91b95371b4e649d3f3aba7486e955d35bca37d56e409d513acb6e0cdd59bc93f827588ec3dc3b399b741cfbe1d883b397274e7d5d1c379a6f8ae095c6e4118625cd055a2b34686b60d1c1adeb6426c74d8cdb1f365a6b88d915b4336f56de8d74daf1b4e16b7ed781b7b42d4716ee69dd6b3b3c7854e6a1e4e453a7e87027dc1ebaa07d26d019a043467690ad089a75b4876c3ad3b9a78b6526d9ede61eeabe6c7a32e495cfebbfc7e51002e0e644ab8a25161df823fce7ba6ed85e73bd5a8bd903b613646b38b65179e35ac6de44289a916bc3840738cee71f8f3efe7e3f02f1e96be5c8296f1d9e913e777fa8f7960f8c26f77a4f379ef5c1da853f0d4a247c64e8cfb1daa19cc486881b14e2394c81f90ff238e432b03962e4cac59fa37bc7158def9dc63bbd426c8e0125824db531a906551ba84351d88e1d0baa7a262deebc9ec9bf3c81b4c2716d033706894d1d1bd3429b74b1031e056bdb07fb4f145e3fbd117b4d03320f0427d88710f95bc33b1277451762143456d7790f055fbd49165da6ab895c0a7f65136a4dd07ea4b246b890153afa7c46beccc7995433ea6a48d94db30aff2615ab20106faddb6406e391aff36da7124d919ddf3a476f6ae3a9db3bd867b8f01b604c423a80cf06c5c7139f27480e8cdd9bbc7e8510ee15dcdbbca77e6eff5e8b3ec67f38fe51fdec0e57ddd005a0a53c717a3af735f40bf377fe10a1e1e340ab7a3ef0f1f15c5e98e791f724cabf3b809b0585f5f41a58677220a282c9eb95090e21fefc34e8c99198e236488e90bd230624ec3bc8eb731a5082a7af4886aa114ee29e95524a2914a12d95498a90553ff2f596a60d6dd8a92bf95b48bf8938aa9f241e68d951c12b4d784ad0d1aa636656f00e271cdd3ad86b32d851dfbc3716062c4298adaf835932bfa9916324c65d6b721801b00465e70ed5d27bbf576b4f34df1fbb7a7f5af05decbbdbb8084f255cb539237334dfd9c19b8e7745adf2dc0839037442e811d1f41357e5cfd39fae3f7f7e20f74a0653f4984d7043a1684426823f0cba0b0452a8e4f0b4dfc03faa7beefce207bc0f8931af801f5fbf8980b904de0bdbe397e0b03b210d412082e50901dda3c607abaf675f023ed97ecaffddfd04020813303420ea4244873514fe2a5bf1280bd06b22b1436888a10f061e645b18433088a39748ff867f0aaa197c30d91650fea43048ec924cf169ea13c2d7a98f929f36bf8f814d14620b1431a8f1723ee1fb48aa81c70b1219a4f9a919f0e7252d4d77866f29aa535c90c93e338ae19446378e55139631cc7ab8dd520220cb4358896f3582586c9599759300e6f9d08ba2d0a72d7fc3055699b1e826a94db68bed1e4a59ccc709d3ab6d9572275359cad761b3550dda5f7148a24ac5c6aa9ad911f2db6eb4e72cac1a6a34266ee0d5e9c5fbd4b7d14fdb20a644ae8efb02da468c22590e32c56258c65d8d23209a4394b5f8a4121ce4ec4c41958f2c32736cfd3a1554b1a5984ea9a621522ac04d8eda5ab4252a2358b1c29ad2d1afab7fd7c5d28f1aad3c268204f5d9b51b843767f0d214f3300e6294aa195502d9b6334c12184db19f626ac0d18e14ab5967f2b1a57e495f9285267671d52d98dfd1ba2705d30d8934f79defeb43a6f08f092259bc80841d1879e61c2078d0144a2a8bd62ea1fd4e66886d24094ad2ac65684704825323a6595cc179a0d37fa77ed002a0fd739a626d729b06b367affee0506dfae635b41b9647afd1fc5c38443fa05f594a9f437197280d975eab3d176f030162b25c74aaaf70cf5e7646f59e331f1e73acf3db1a551b695b53f1b1e0fe6e2cfbd9b733b07ae6e8c0e18f694aa25a151ceae595cde589c5d694b6f5ddfda3fd5b489334a31fd2769a13410231a5078960b3086275c60993a160d27fed8759a5f5ff68545673a1cd7b42e9bd2c0ba195cb6920d5cdbfc36506cafa58043f874250361ccf45168ac5321a5b34d3ab1056542b2862fccda19efbc337970e4ba11ec6b28ea9675e67f9eaa52081f5c401082b10a621f445388a8119e23d848e8945131e26d44db89dc140628a854a8a9a157c2b7c5bc0bbd17c030a46390cbc1a1c348c6aa8d9d1bca3a000fa829c06860fa8248858b0d0c1f5049109c91d0c3a1c74a8e881d243a587ae901d242250bcb479d0c55989c3d8a8391884b1350c7580ea11d4c3a887578eb91dae3b187730ef6b4a43d207b00fea202c412083d10b1223243a0891116c23483c2078f0f321da63b0c7718ea81d3c3a647518eb71f7c477c8170fd31ffc40107ec103720c0425486590fb2206453890e10d020cc4268880110922a646148df91fb231447109000f1c1de83c187980ee91e8c3ea47870efa1e483ce07a80ec91d5c3af074f8e981d483a307468e8e1d263a807550ed81f5848d892c12c5254a48ec95592fd26384d609bc93b327a85a64c41130226bc4ee0b38167830b0617cd591a8235167464e911d4d4e3a9ca93b22b2055acab818ad31b162d2e609c91392f85ab098613acd4c9b976bbe6ae5a5bb4dd883002980a701f405380d08000 i)*1000000+(SparseAxisBook1.atIndex 3083 0 0 24164 0 20 6 0x488004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885000000100000000000000000000000000000000000000000000000000000000035402000000080080000000026000040b0000e08000000000000003ff000000000000000000000000000000000000003e 0x2fbefbefbefbefbefbefbefbefbefbefbebaaaaaaaaaa279e79e79e79e38a28a06933c5140 0x2d793dcf152ce3ede1bfdd86a4f107a29e86ef7d4cc435090318747b40cc463de9dad91a66a9d0b886e7f879b249e235d1dbea620b6a9b4634300000b3a9c25702220fbb49ae6c4cd1c252d9128aea211d18128a9a343b23fccb4b5e3d6ca76e12c8535d9c58da7ea67a3e505f5185cfd1186991615) i) ((PackedSmallAxisBook1.atIndex 7422 16 16 4 12 0 0 0xc033d060bfb3d030bf04cff0bea4cfb0bc46cf5093caceb06e5bce00975acd60026ccca06dfbcbf0912acb50912acab0803aca10713bc960ba24c920631bc87043abc7c04a4bc7105f2bc6601cecc5a052dbc4f054cbc440815ac3a095bac300b5d5c2b0031cc1f08a6ac15094dac0b0b336c050b176bff0a1a9bf609629bed0031cbe109629bd804fabbcd06e2bbc20b085bbd00b0cbb10a678ba9006bcb9d05abbb9204c9bb8706cdbb7c0ad95b770049cb6b0adb4b670ad54b6305f9bb580432bb4d0aaa5b480ab94b4404e7bb390aac4b35095b9b2c098f9b230096cb170096cb0b09379b020a5d6afc0a0e7af50035cae9005ccadd0053cad1090f9ac8005fcabc09029ab3005ccaa709569a9e07feaa940096ca880a345a830026ca770a0a6a71066eaa670607ba5c04f2ba51058fba4609768a3e002fca320a094a2e05a3ba2309f05a1e0599ba13069eaa0909d95a0406fea9fa084199f1086899e8055fb9dd0568b9d200dfc9c600e3c9ba06c2a9b00677a9a608ad999d0989699708ab898f08ab8987007cc97b002dc96f0605a9650605a95b090d795404f9b94909644945089d893d04f9b93204f0b9270096c91b092c59160615a90c092d5907092f4903092648ff091e38fc04c5b8f104c5b8e608fa58e108fa48dd08f948d90094c8cd06b3a8c308e148bf06baa8b5089c78ae05fda8a404f0a89a089d6894089d688e05b2a88406e4987b04f8a87106e4986804e5a85e0890485a04bfa850070e9847071f983e0877483a06cf983107e98829069f982004e7a81607e2780f0844580a032eb7ff0558a7f5073597ec073097e306a097da0299b7cf081b47cb06c497c207ea67bc06ae97b306f197aa07eb57a507ec57a00023b79505f7978c0562a78207d6477e078c7777042ca76d07b8576802fab75d078c67570439a74d0329b7420553a738079547340576a72a0452a7200452a716074b6710049da706075e5701066c96f8075b46f4043aa6ea0292b6df043aa6d502fab6ca044ea6c004aba6b600d5b6ab05ad96a205ad969904cea68f06d6768806d6768106d6667b0706367802f9b66d02f9b6620698765b02f9a65106d7564c06d8464802f9a63e05a5963506a7662f05eb8627060a861f04de961604de960d04de9604067465fe060185f6001db5eb067555e6067545e2067445de066c35db066345d7048795ce065435cb0276a5c10269a5b7063f45b301adb5a801f9b59d04f3959404f3958b0295a581050b95780091b56d060c4569059175620543855a042b955105e8554c05e845480385a53e05cf55390514853104229528045b951f02eba51504ac950c05b0350905a7450505a03502058654fd0281a4f3058744ef057654ea048e84e2057244de04bd84d6055554d1055544cd055444c9054644c5054244c1026da4b7026da4ad052944a9045784a102c3a49702efa48d0173a4830016b4780016b46d04f5546804f5446402c3a45a04be645404be644e04be644804cc444404bf543f04bf343c048c6436048c643004587429048c54240176a41a048e44160489441203fb840a0474440601bea3fc0185a3f2046443ee042763e8042763e2044d43de040d63d8042853d3042953ce042943ca042643c603c673bf03b473b803c373b103c373aa040133a703f843a303c3639d03e7439903be639303da33900012a3860390737f0322837703bc43730330836b035c7364035c735d037f635702ed834f02ed8347036063410360633b037a433703605332020f932903624325035c332201ac9319034c4315022e930c01e193030108a2f901f292f001f292e7027382df00d6a2d5022a82cd022a82c5030632c202f352bd02f342b9028172b202e642ae02dc42aa027872a302cf429f02ca329c02c1429802ba329502b2329202a7428e02a0428a029a328702933284028a4280027f427c027a427801b082700266426c02644268025b426400d3925b024d4257020a7250023c424c02334248022e42440218523f0218423b02114237020c4233019b722c01ff322901a67222019b721b01cf621501cf521001d0520b0149820301cd3200000691f7000601f7000601f7000601f7000691ee01b741ea000691e101a941dd01a241d9019a31d6019141d2000691c9000691c0000691b7016c51b2016d41ae000691a50006919c015741980006918f000691860006917d000691740006916b0006916200069159000691500006015000060150000691470006913e00069135000601350006912c000691230006911a00069111000601110006011100069108000690ff000690f6000600f6000690ed000680e5000600e5000680dd000680d5000680cd000680c5000680bd000680b5000600b5000680ad00cb50a800cb50a300cb509e00cb509900cb509400d5409000cf408c0006808400cb108300cb10820006807a00be407600b7307300af3070003e7069003e7062003b705b004f7054008840500006804800067041006a503c006b403800067031005d402d0055402900365024004540200037401c00364018002d401400253011001c400d0015300a000c400600063003000130000 0x3ed648d2248ff5b624d2440a99987766654400388776665443222019a59659238e28618408207dfa9ea70011e002a6a96a5a96a4a8ea3a8aa2a8aa183d3e0000009ef33666cf69ed3da7b4f69ed3d67a4f498e6298a629865f97e6097e5f97a5d974009725cbabbaaba9ba9ba8ba8ba8ba8a3fba7ba7000ba6ba6ba6ba59d73ae754ea9d400274ce9756eae744e79cf39a733ab5e178acab1ac6b0ab6adab568abeafabaaeab400ab000aaeabaaaa9aa6a8aa2a8aa2a7a9aa6a96a4ecfb3ecbb1ec7b0ec3b0ebfaeeb800003adeb3ac93726e4dc9b93726e4dc9a2284524c499931262478000800766544431121ae55c6b856fadf5b8d41a83500024a494adb5b6b6d6cec5d8800000283d87b0f60ec1d83b0760895d77aef5fde9bd379ef2de3bc7786f0de1bab77eeaddc003776eab3d67ecf59db3b672ce000342686cd59bb34686ccd989bc9bb9bb9bb0005da5da9ba9ba9b93b63b69b83b63b63b60ae15f2c657caf958000000003ff2ae55ca995000052c618c319e34c678c319000c658c718e30c618bd20240d9764d9364d8d465180051946d8b5dd7761d775e86a188661885c00002162e0b87f615854b8852020440083deb5b98c6b160a6ab36b36b35b34b34b34b337c47c40007c47c4b32b31b3100000a1abbaeebaaeabaaeaba2d4b52d6b9ae2b8840f38421079a0f79a0e799e60020d8360c822088a49648e388086081f79e79de38df7dc0d80d40d33cf2c807ec665d2d96ca6592994cac0000954aa5318f0743bfdeef74001dd0077000000076fadd6b0b081b0bb07b0ab09b09b08b08b07b06000b06b03b03b05e9f4f6bb5e974801d1e873f9f51e773b9c340000005e8bdc6d83b1ae0ec678d319e0ec651eb1963189309a1300088d11a23c4888f11a22c3d87b1121ec3deef7cde358ce31705ab5a6ca6ba6ba6ba6aa05a05a64a64a64a65a69a65000a65a68b0b0afafaeadacababaa000000a8a9a8aa3aa39fcaa2000000aa1000aa0a9fa9fa9ea9e0009fc9fcabb576ae55bab756800000001566ac558aaf55eabd56c6f8df1b635c6b8d71a633c66000000000018cb18e310010b21642c8570aa154298530a6142e85d101202427d680000001c86f8b86b6aa5000aa5a91aa4aa2aa2aa3aa2aa1a9fa9faa0a9fa9fa916c6aba6797876050a6988776654322019b93726dcda9b53666ccd99af3626b8009ad35a6b4d5d37a6f4d69ad35a6b4ce98d31a5c0000000052b4b696ef7bcdef5ace300000008776555433222100ba3746e85c4b88002e25c4b891b899132b9773ee5dcb7978763534302010a8d46a14fa7d3c014ea6d367b4ca65329634001ecf67b88aa623158b45623148944a2712a0a974a09a07a07a08870a08a07a06000000a05000000a04a02a02a03a02a01a00a009ff9ff9ff0000009fe9fd9fd9fc00000015aacd66b158ac55e4d26ab556ab26badb6cb0002b9e7aa9a67a12c38307601d7af4e9cf972e3c78f1a28a28a48a49a48000a45a45a45a4695ea46a47a46a45a3b003a14a0ba08a0ba149e0a1d9e0a1ca1ca14a14000a1b000a1fa23a230090009ee0009f1000000a1ea22a1e9efa1ea20b2d92c763b158ac35fb057ebd56ab55ab800a0ca0da0ca06a07a0ba07a0aa07000a09000a08000a07a0600572b962b0d86b96048a46be91ae57abd5ea03a03000a04000005000a03a02a02a02a019ffa009ff9fe81c0e0702000020200003f600fd7fbfdfefd95a249580095a5595653952539465294651546508b96176176179b799e99e9b699e9b49b59b400000099e99e054d50d0218ce328860fa1da1ca1c0008e1000a1b000000a0fa107d5a10a19a1aa19b32d32cf2b2dc6dc2d02f02ee73c9f23c7f1bc5f13c4f0fc2f0bc2f03c1f000084f09e1342584b09106a0d41b08c0000080500a0140213b4dc4ed35a6d4d44ed34a674cc0000013b4c8dd1ba92847649c9292524648c910011ea4749091d23d3548fa794a694a5949400a400a300a0a2a0a19e79479db0009e60009e59e49e40009dc9e39dc9e19dc9dc86676544333210008c91963244d00113626c638c31863146189b1822d45a8ca2d741cf7340c5ad2a8c11822fc5e8bd1762ec5d0011700045b0011622d458d5353d4f53d4b51d4350d3c0000000cef4ecef4d0023083dce731ac5ad60002e3b8ee5b92e4b8ee0b8ae0b86e0b82df09425cde6c019a006673399cce633197ca6532d95b75b6cf6cb38b6cf67b5800016a135a80169000002388000011c23781702f1b63746d02f1b1febfd000fd1fa4618c51862ec5d8bd1822f45f8bd175fa3f48e18e58e18e40000008e16528e36528e26528e18df6548df0008db80773a73a8dc73a8db8db8da8d78d76325d06328d7002fa002f9002f8bdef3bcef6bcc38bd2f4bd6f4cfb3ecfae5b973dcf33ccef3aceb3ace400ce6721e0f1fb027e80203017ec01feff7f3f9fafd76075e7de75b71b69a699000f6def5f4f4f3f3dededef20000f0f1f000efeeeedfdfdfedececebebbeeaeae991891890e91391391391700091791391691591591491491300096196196096195e96095e95f95e95e95e95d95c5d895b00382e078100380dfb7edff7e0037bd737bdf77cdf37bdeb79de778de37800377ddb76dd774dd374d7972eacb94069d3a3467059f3668f51e4864780011e1e6c7779af363b46f8debce37c6f5a59568676543001c9c8c7c000c0c6c0c0c1c5c1c4c11bc377f199dfc658c91908610c8c718e310008c3185da45d8cd19a33c698cf1a233c668ca000004648790f21e4638bc8bc8bb8bb8968968b88ba8b80008b98b98b88b78b68b6d6b5dff7dd6f39bdef40cc32fcbf2e000000032dcb32ccaf2bcae88c63188ca20839cf7000c6b16a88676555433221008888765443222100007dac91a4498b315e2c457868d021a4348ad1562ac548a90d000453001148004518a114227c4f0010d21a44e89b1362643500296a56809ca518c1efeee0d11bcb1a8898268676454333210086486386300086286286286086186085f85f85f85e8598598fa3d8f63a8f23b8ec000023a8ea398e2387422e00977870611512428aa298a22789de2899e289624891e20022388e228001fbd7af9eba78e9dba7401739b36d6b5ed6b36d5b52d4002d4b36d1b4ed1b4ad1f6fddf6fdcf6fdbf6baceb000f5000f43d9f4000aabaa9a69a000269e60239639230005e25e18205de7de75dc0800c1c00c1800c1704c1303c0c00c0aebbb301dd7379dcddd72c01cbe672f75c5e571793c5ecbb4ecbb3ecbb1e9bad003adebfb0ebfafeb3aee070781c0dd80377bfddef37dbcdeef377bbee7b8edfb7e8c00003b6eb3aceb3b56e1b8ed3b41855676542232210c6b1a003cbf2fcbf43afebfaeebbcbe77ccf33cfbedfaff7e005fafb7cbe5eef57abcde2f178b2d9acb5fafd7ec963b1d800160b02b6c361a987060544023211d469f4da6d1e8f4a000069349a3d1e8f471a8800878686008485848383008182817fe572793c6e471b8fc6e352b89c5e270c01c3def62deb7ade779de7788df78ddf7700376ddb75f5ebd07e9e7a78efdfa00ec03a8094610001af6b9a00316ba4145e8bd17a3f47a8f000a3d45e8c51da314728c51bbbeefbc2efbbaedbb291a457cbaeeb002eabaaea864160b0b82c16110a8400213098441dd30785c2e170a83c260f08000020f0682c160904ca0004c26c9e4efb92c952a954aa552b1991b2765acbd96b2765400000b28002c9d91b256457f2fececdcccb009a9087af0000157aed62b15cac56ab75aacd66b157c40c2fbedbadb6bb2baaaaa9b2590016300002c561b0d82c160b057abf5e8d00000007d465f5187d3ea2b178ac5a2b14ce718c0001b86b6a86939462083dee72dab62d60f95f4fe57d2fa5f4be5000fa2003e8000f95f2fe7fcbfdfdff1fafc7e7f1f7fb7d7e9f3f97c801f1a1a84a1684a1000a0e83a0a82a0a81a02809fa7faa8987777600544097365cc972a4c78f223808c02280d8360d83a4e338ce8fa2e8b8ce83a1e8000e838c6cdb28c5ae839ee6812c98f32264cc898f31a62cc5989312624c300130e614c2beebadb6db6c02baaaa29a28deb78de379de378ddc0000143ddb7600374dd77490720e41c83904594b28009020000047e9011fa3fc7e9525393e4f94a4f94650940000024f93e4f9224e6baa67978765004088222882218821f87c0c87a1e8680086a1a8761cd033fcff3ecf4000033c0033bccb32405010000000000ceb39ce338ccf37ccf33cdb34cd335cd333039038df7df5db5d34d34cf2b80e3b7edfb7eddb7add002ddb76dbb72db402db0641800000bdac1a8434824120b0479c0a07027fbfe03008000200ff4efe5d55caaba580ca72aca72700327ca327c9f26c9724c8f22c8b2100132664cc898d31a63cc698c81a62a06988ae55cab9c6f1ac6b19c6719c6717c6317c4f16c4f13003148a91562a4538a314a28c4f89e0022845050314227c4fbeef9beaf9be22589625bd800bdaf7bda25bd2f5a5e95a5400320c8a5a96a55c8a4e94a4e9223292cd199c0000045400000661ccd98732e61cc998b31663c562712c6633198c00c40030f86c30030785c1e130600bb60aed7dc0df6fb80bf5faff7e970df9625b9625996a599625795a56942509400093266c9953254b95264488e000468318045870e24300f213c830203cfbffbdf7c03bebac39c30e36df09258594487baf75edc0c81902e0540a814002048008100000040280f00a02c0680b00a01c0380701201c02000fddfd3f7c5870d8be02fe0bf62cdeb376cdafeff9febf9fe3f7003f6fd7f5fd7def7bdefd3f2a568094e518c1ce7b9c0c00baa0977870655f8fe3f8be1f87e0f83e0f7fde003ddf6fdcf6fda96cb65b2c954aa572a954080102944a651029649238c00227df86081f71ed8d9d8d8d5d7d5d6d500d400d30000009db3a9a9b20000a9b1afafb0afa976aed176745d6ec75bafd6eb757a7d4e9ed8000000743a5d0e8f4001cee7f3b95cae6f3399cbe5f280000e4f1791c5e371f8dc5e171385c3b2c02b02aa690289a69e6000960096979897968e958e948e8e939191ced9d739e74ce600339e73ce595f2c671cb19c337e6f05a94ad013949ce7c5f0fe01d1cbb1a998813837365544321000ffeb636d00408776555433222210ee76bb7daed767b1d8ebf5fafd600003abd5f6eb6d8da248ae2b8f77ddf77dcf6fdbf6bd9f67d9f60000017660d8360fe4f8fe30021886218b57e2f8be1f87e1a99558776655554092525649c93927250c2c9400125249c92923246464908811022144388510620c408810fe1f43e0010f61ec3d001bc0142000028340a04fe7f3e9ecf6793c9e000013b9d4ea73389c4e26f369b4d66b35e4792e440000390e3f8fe3b8ee3b8ee378ce338b8a45229138944a231188802211087c3d66169200000000000000231462b0f622c3d82b0d60ac15859988765543332001f7efdeff5bfcf8f1bc077efdbb6fbec3bec2bec1c0c0bfbfbebdbd00bc00def4f7bbde9743a1d1e86f401cbe5f3f97ce7be0f701ac62c210a929881766223534321098e600026098a619866097e5d9765e9765d9725b8c1ef7b9ad000004b12bc5c5c4c3c2c2000000c0c1c0bfbfbebdd7ebb5daed76b401acd66675799ccea355a8b85bec16eb6db6d96cb5902d600b5daec16ab5ed7b66d8b62d7b46d6b4400b46d1b56d2b4ad488c49331200002231087c3e1e47874361b0cffeb648184488776666252343201fb61440d2240d6718b5ed6ad28000253c5f16c5715c5400c5314c4f13c4f05c4b06c1b11aa0797870565443194e528c20f001ca529abf3f4f3f2f1f0f0efecececeeeded0000886764544311211000b5b4b4b3b2b29797979797b1b0b0af9ce76a52b49ca310020ffee00daacbba19182283373464543210edccabaa90080076a988876655543001b5ed6b5646b52d4b4ed3b4ed200000b4400b42cfb3eceb380000000b2ecbb2ecdb32ccb2ecab26c9666cbbaa89877760d7d2d6d5d5d200d3d3d4d3d2d0d1d0cf98e62986610000000000000009825d9765f97a5e8c62f8c22f8ba2e8ba2d8ae2b0022c0022b0ae2a69fa5e97a5e97a400000e8fa2e8ba2e7fa1e7fa09f93f27ccfb9f33ea7ccf79f13de6f4de9bd37a6f0009ec0027acf49e93d246cf39e73ca794f29e13c6784ef83dce6b5ad5b1695252080700644543221118ca328c400002308be2e8ba2d8b22c8b22b7edfbbc002eb6db28a28aabaa9a680279a672371c9649238dc8a186081d7dd79d75c00e6ce699b0a99880766511147be0f7356c5a9294a000e06b64691240ca0befc70c2fbadb6cb2cac0029aa90289e79a60009628a3b15eb4eab3804e9d527cfa73e951ef39bd0336b62f7b4eb3cab29ca400ca328c9f27c5f26c5f25c5f17c5f18c0aba0977870464598667665433200018e8e008d008c00008b88888a89898887dd0000bcba999877af2bcaf2bb00000aeabaae6b8ae2b7adeb7adeb6baeeebaeedbb2ecbac00b8ee3baae3b8ee9ba2e88876655540302110ebcebbebae40038037db6d75000000cf4cf2c71c70bef9e71822676253343210000ffbefbfbdf7cf3beb8e39ef000d800006a94ce314b5295a4c1204410739ee00cdc1b119a98816a955686765432110bf7ef5dbb76a5ca96ea54b36ac80d448969d1a33e7259b2e4c803060a352952a74a880a0027809d366cc9800000972a5497efdfc88d1a3c63d2df2adc6888876664543332001d72d32cf2cb2c80af1af0bef7a99887633544302a6aa69a660269e89e696491d26fbac6d244800000f1bc7f1800f17c3f0fc4f0c00f03c2f03c18505fbf80fdfbf68f9a3d0001a3aaaa8a9a8a2a70000a600a5a4a4a3a30088870605440232118c6400648a8b8a64898888878764647cb542c59b142bd5ab5aad00078054014a9d2a3468d0713e74e9b3264c9a89a79a68658648408a28e2b3b3b1b2b1b000b0b0afa8a8aea8a8acadac0000abaaaaa9a900a8a8a7a3a6a3c72c70b6fb6eb6d02c02aaea0299e7a270009669639238e18700056511433221d0319c3aee752d4ad1d3b1d8c0000b058ac161b0582bf5eaed76b15c5578766543322100b6db2491a440d86bf5dae0000001add56ab59abd5eab53a887777655433321108f478011d00466331c8dc6e351a8cc663318b25905763b1d8ec561b0d6eb75b00582c15f00000002378d6358da358d6348ca338ca313a8ea0051a8b45a25100143a150a8341a04fa7d3f9f4f80000004f6753a9e4ee773a9ccde6f38b6b6b5b4b400b0b0b0b1b3b1b2b1b0b0931f47d24b92a4a92a4990a420024290a4692246f3f2f1f0f0efefefeeeeedecec00eb0000e937e9eae900e7e8e7e6e6e5e4e4e3ffdd600134488ca2d6c1ef739ad6b5a0c0baa09887706554e7cf9f401d3af4e7cb771ddc37ef9080700655114223cbaa988377765500c803400cb973e7cf9b365c98b1e2a999877000655443ff6d6d84a6887787763345432110ffeb636d12005d655b8d2440a000988770464541a898876335443020fb50202ca200ffeb5c6d12008772622353432201b0a00898770565119887765543321110c9c9c8c8c8c5c7c500c6c6c5b6c4b672000dccb777a8898778733655443322109787764454432210c4622f200bce1ef379bce1b0180c2e1309808987765334320010870e1418101fbe7cf803d00f00009778764454443220a9980070061151438776555543321110ad40005273946317c1eeee0dccabaa988777bdbcba88988876009a958776654330020003900e3c786fdfbb6eddb93664e04d2c2ca240b362bd7ad56ad5a94e9d2a548051176ec58b166d590002c58af468d686175f81f79e75c69a6da01906000002c10ded60d6739c8108c1ef7318d6300b9191008d8d8d8e908e8f8e8d8c208c889f6b64692440e37178bc5e270f87c2e170800000000000000000383c0e00037fbedf6f77a000023779bc6a66988776544003d96cb67b2d8ec40000d86bf5fa3d768f47aba8980676151134329876553433020100df5ae34924407877565444322110c562b1389c4e270f88c3e180000006170783c260c018277608000000604000000000000000003017dbedfefd7ebed9af966bdd9acd79a4dd273a2f7c1ee0358c6a66977876454330b4d9ed167b3d9ecc00b2802c963b1802c162b0586c000afd7abd5aad56ebb5bae56eb4002827662454332100a85429f4ea75369b4da6800014ba652e9400000000000005240000005200146a3d180000000000000000028945a24fe873f9fd0a8140a0d027f3e9ecf6793c9dcea75399cce672000000000009c00001359bcd66d35000000000000000000000000000000000000004d00000000000133000000000000000000990000000000000000000026330984bc0000000000000000000000000000000000000000970025b2c96002552b95000000094ca250000000000000000000000000001270000000000000000000049a4b2591c924723914824121904823e00004763d1d00472351a8dc6800008cc5a2d178c45e2c008a802280000000000000002231388c4a220000000000000000000000000000000000000000000000000000011087c3e1c0000000010d00430000085c221109854261000000000000000000107000020c00004120b040040c010280c0400ff803fdfcfe000000000fd00fcfafafbfa00000000000000000000000000f9f8f8f7f6f6f6f4f5f4000000f0f3f0f2f1f1f0efeeee00000000edecec00eb0000ea0000000000000000e900e80000e700000000e5e6e500e4000000e300e200000000000000000000e1000000e0000000df000000000000000000000000c5dec5dec5dedededddec5dedece739ce739c8318c6300c02c006318c6318c6000b8001058360d816b5ad6084210d816b5ad6b5ac1b58210842108436002b4a9968676645400328776645400322110000000c800c70000000000c6c5c5c5c5fbffbfffc6c6c6c6c6c6c6c50000c4c3c3c2c1c19877666544332110ffdd636d0040fb5b1b492440dfc37efddb76ecd9b35ead5a7480d0033800003365cb931e3c78b0e1c78f1dfc57c05fc187002c17efdf960254a93224488f1a3458b162429a98776666050343826884848383827f817f807f7e7d7d000000000f7f3df9f5e7cf7f1dfb76945ef83dcd6800002d8b9000686760151413d1a33e7cd9720001771ddc38b0dd79787650040311218847465541312110f7800ef39bd8000beaf8a986765552423201e00001d1bcb18a8992686765443332108772622533432010ff5b248d22008776665004032211ffbce58d12008667654433332110d64003489000b6db6c6d2200) j))) i,((fun j : Nat => (PackedSmallAxisBook1.atIndex 3428 256 17 6 35 0 0 0x8280df8d51e9801f408782fc584007d1545f890d8c01f3ff0c6d4342007cedffec5048801f412eb864102007d0ecee5f038801b64bd94d40c2006dfcf57aafa8c01b60238f2be840062b035b6b0190018945a06d3e4500453e2fadd009400000000004a0000 0x82d3c09befa2e7e61dbbb6d381b54ba1ce064fbade3ec1b1052916306b00caaa43ff9351dece5e09b57a62b92407f699256f846094e20ad0229030936091a3b77ce22b6cdc8a443c4a1dc83d3634a0f838e9281e0f64b2b3a350dfda70b38db30da0f57101d764126a2f2376b084a097193c765e50cb8dd566ffa1c3999a2234b659b40673d8d478c73b6c003edd20f3c6f96bb43cc6f1c0d49641eda102c5218588516479e988580f8bf0f68c5e06273cb9c084b92d3c9488996c998f630c7db1b64e895436e6a24d064e680bd91168d34a1ebb58b303cc2f91286e083dbe0cf07052318abfb5f8311a85db05fea1dc88af9d4e2715d2bbb2e28654a6e45b2aacf5094d98624111060ff62a2e299304995dadf887469ff30f73b214e1c84d03d83825aa9286b34b0c20b6a60f5212f6afaa032a5e6af05a80218109fcddcea116617eb81e72051f02e321f4a0418f872804f008b0c038b4eb48000000000636b8f540a0156ca40f564fad0134d6cd80c832a9020400be59c35766e3088d4933d31209291261fb5bb40c39a246f3833dce25c17f58f45429e483cc850419305092ff93c80e01bedfe19c3c2e705952956589630b2c92df50cc0cecb001e6371a37e18ae97d35d22a4815c4116bff171faaac880776e18692a13250e8ceacc0e4268493b147f99b5a91cabab9f07085673f19992d93c58c671711c4c50adc5ce15475170f304085359b36112f0e61a446d01e000fa66d7cc397267240c691aa8826be0fb4071e6fcc01909a5f90231a8f0c025d2cc818dbf5bc05ae46aa5151ad60909605ce591bfacdd4c67ba1fc913a9d02d47f7577b01b4f7bda463cbe70e1bccbd50450bf732711da6e3dc455de9f40fc61882843eaf38f10dfc88d4337e4b2410f086afc39e6138a0bbe3cfe42c2537e30973e3adc24f3e5ee088c0a82020ac95850063271c81c5bae2c04c74888c09b788b0079a9863818d8b7a400e2dc35858bad56219a1e4ad45c5cadc914aa7dd841650e2d30a5886af00c70a31200a39db6c569066fc139c001540e2f129e00000000005ec0b3b51ae360b52341fbe9467f3d4d90efaa1573fd93a2e4c056d1542ecb40c2a25cc7ac97c6434731c60eb75b70e2f6565b2ee0986692743f8b039efb1782766f7df57b3e911d8b4d6e77175f1c38791a95f51a4389eb7634497b917342383c5636f47e9954a2aa862aec8af5756c618c53884b2ed31edc0694ce3d3e2d228353ab404aea904c9486a4ad4920fd170d81b7298992d1e16257d6f9d8351585ae08d464798215b6ef5ef0432227701450bdef26cd317f86ac219eabc16e578838a565d9286ec19b608fc8a4fe0febf889c7c38a0fd5decf80a7f2ba9e6589fb38b8b66ed5e89f5d4c78683fa9dfc80f1c57af2d9cb5db1b80ab74b51fdc5a9448965650eb8379cfed601b64c81aef5b625507769ab42df991e3738f72bc93e9daceaa3776a54e9ec594283b8169b961b519ee11de069faaf89597555d516f5c2f7a1bbd5d2016b4a7ab719d8db0b0701f6e739b91f1f186e34aec4dcb38584d66ae52a6998be680265bd079b98dc449a752b7c19117444cd0e541f7cced3212a5ce5c3b58c613f85420b578397a213931f9824cb1f81c162b02bdd50622a2d52b59cbba4a15434a92712b29a5f229b4558c27426a5ea4e96b56662d5f858f1331856208417c4fd08e62d749b9b825c50072e5686c298953ea8e115323bf031499b730697b0a47a65b72d83a95ca76b2553e4645d141db04354b88a73cd8d2f3d2b5db75bebd657c7daa569d50e554713b7c24fef7e4e5245dd88e60b5073155e53dc8153bef16012851d99b5ad037d952e6f12c6480ee3101891dde614f4db54153a7f811a4c6472ad52667375e46ec1baac9aa2a5a72286ce4c887e481c3206dcdc9878fa28f61cda60ed86c3dcf29198919f945e4e2a521628f9a585104962f14115c35c49278754107ec68703d6285450da0670c032be01bd0b100ead828a7e143093e903f41fbd4440068ec416c14c08e4403cfdc5ec09b887e8010ea20f11691d1e244fe677451021c21441ea20501087a4adb40efca95908e9bc0f403d1bb491b7c1df7439ad62b506e6f5ab3f7c9cb44eb2cac5c3c7054e04ef001f0973984502b9cea764dd4da60631961a4b882516903bdbe515c9fa02fdfaf0bd406674b1a91338a372389424776265e876ecd2bac423513db982209c6e4e20485e529f20d532ee8f3989409030f6e5272ba90573263e1a518393dc84a99fc37844f0fa0e1cb10e550cb37fc584c2f393a20ded9c90e3063ac852f6e26c0f9959023877ab9b1533394b8a6ca072c34a27a06119be21f0576eed0c04815d79d5965b22dc4caa5f626f03b02d660f96d4966c1a68fd2f5a37244c85f320695f8960f5b11e9798a20e4aeed58e2d535fa655d65832d10a366728be21824c1c5a18fdcdf4b79f166d8b1c877eec2b46bb97fe630d771c51525547e8534adf5a8db17ac8d06a50ec039ff37e000000003272970d58ad89f42bd319d0d5c6bb68fad1320c915f9db848cdd3578d59ab9d9cac23482815ac65de8a65c6c9f54ede081a890669e55680fc36a6676d3550fa591ab35c840d93aaaff1ec5abe0f064c51219b06609ddd7aa17738b915025d5a53eb4fa6bb3c4151e499b508a87424242e0fa8fa0499fff8f8fdf9c477cc15a639a0e5d695c5160cc9e5bbabe49d20b19375615bb19b544a3cbdbdeb80988b9eed49cc6f6a22f4f06912edf26be939bdd4e47c9ce681f10efa7ce9a9d45c6da7bf6232fb28c917df9a964b02dc88e50bafd246f7487a1b6a48ef8dac09cb6ad101a3e671b704b5b0922131d989d855eba784f24758f64dfb15eb85998aae5698f192440577ae94d6bb5c4a3ed8c5b51e2c609e1dc62e12d512d899be69b1bfba5cd499561c67dd92d1384a7c9adc9898c68dd320b91659623b2ae24bfbc575c13580be26dfec5fb181bbaf3aed605d08a5408cad3fcbd60735fdcb0d91b31585acc154c26bf6b86287e203b12930e9d87e55a32c3ab85e75fe64ebaad3c64d40926f2bdd5f557df8a441a1f44bfafa32a2fd3731d01e0cdbf804b436dbad5b6a71d40bed44e563a26474ef0ee83a602c795cd6e5cace4e870176c5a87c5b53091fa5b99fe82ed0bbfa556cc33297b58979fa1aade1892db2a5336707ac5dc37a566769bcee9810d55836a877ffbf8dbd9c41f71e7dc0558f4e79b2a798c43cdbcb45d981e514e55cf0e1580b76d4313a3c764749dd99905a0ec1068b977131d6a374a29f520e4b7fc8feece24980e55f6b3f5ff5295e3b5ca26f11c7a057a3c0598bea14f841e3f551b6f0bd659c6a1c64fa33d7451f15e02bba0aa40fa8e528ae88527dc1afad75b2f520b4e205c04cbed478a4d53344d19cbdf76865a6f7a3fda33459e41f9218e465238c6b6b77f2601d6827b3487099589a73f4ebf454f8d5f6a9a61153c689dca768c7ccc95d70e66239e6d3abda2dd6156391516a4cf373b5ddf9298b02df9c357c15f382b7ca34de5ab49a652f17fca7971f82e7aba8b1ff25f4394bb2f1e1a5a976920414b7131eaf61c4755bb30ec81ad8cbe1d58c07970ad5e1d4f7930262a8f181ae4a2cbf41bbb05df7f55e2ee4e183976abf140b894d80459bdcf1ad605019a26f6d8d711fffd174aebc72955371be6e6578434db1b5761128967ee8d41f887e060a3ae704fee649598cdc1f1342c6d7ab9e7ef8532f3bb6ee275cb3607b9ea8f7bdac7b7fe4e2a999046eac5200b0b9668d98b632842e32205b86087a80eb747ec40981fd3508bda63f9e40f12efb9db50e2d51d45f3fe793d7d7337b4e8fd1af8ddfa572371fd2ae621e9e51a880f72610173111a1a6266b8051b275e6d01202ae2ca88154b70c0e9ea85f974f5033f8af4feb6e52ac9038e8a9378d241daea71a00d01584f1b9624476d70179373105a8b8635d38d973aa030c0c03d685c2dc2d3b2229c5b56c30ec26acd1bd7145919212a82a08f48ffa21102a739ade14617925d219fbf6e0f23f132c87c498964d0496d8a2158a1f50a8038b08980cbab3f8991a89f58d2eb934c1e6b286444d544b1aaefd9e83f65c4f170e65a76e9ef376ca4a2772fb941c85bc6320aec708d98e6b1eacea307bb7be9b75791fac09695d868effd78b2e14317191d7e368bc90ba865cd85d0d2da7e4cfd32a0e5a6a33642e25907eebbabd8f10e95133b41c8df7618c4a95bb43a300c70a125a44b569a02832f3a29c8d41bc0de458cd91478b502715db8ff164b8c40cc4ef21c9ad8e10625d17b82bfcbecbeb2ab43ddde44038f6f61e94770c80fab919fc701ebff93fced88459b718371863351ea6f5b1bf8582c8b44de261cef2cc30dcc0fcd7905d34cc48ee44d5d5803f7b2988aa8987f81e50bf0c24655c4782f650fdcbf165c0b21071a018a1781fcc6adc4af5e83611248ec4fda97ea87ac5fb64bb61402adc7801a78d5605e35681c5f5dc45954fea165de8955c051bf190d2918945ecd5239eeca1fdcf54419277b825835bd1920c9de68b7a82b7a0ba714e4474e4a30d6186e7e74d1a72c19812c8d877405c47c5ede649c61a8138ea64958491fdc0c0a1d4421f38a02faf7c6e01079dde94a4132216e5eb2326e12cfff6b67eeb488140269e655f0eee900ee21aafc7375fc6a39a2f9052ab1b1daef724cdd57ad20865bc8d414bde7cb3d4ce4f6f51a707a967db5d988675ac352e0cd268bf856922c111347f7e42538be1bf88819eada6fb27adf36cddb80159f3f356a1f034b84fab46c2b8369f409aa585c40d43c89964ab9195d9cd9cd3c17c5438d2a3a141a962572a2330c2d41b580582c0490ee02112e9bb92e932ac22d88ebe2eba00000000189c4f2a0a7d972b445626c5838cdd9d820309d2b089e4c93436d4d182145dfd2606bb19bc81a308b2c29fff3d00b4bd51b00e4275018d8b39dcb841749c54b36ab71f5b347e0deb33b28612d3b805b7e8ab8315eae46137515f788446263e3b081b9214bac4ff903f52fc072cd33ae31e37a8f154ed9eb08d544e383815aa9e152274c603a45d5c038dad2e0092269c40eab603b06fefc5f01492e4f0a82909124d3871274d2ae7a9421a4aa53ae9b0f23486f37833f5fe662d6bf758265e1fb21906ce192cc644d125d2f165186a9e02011f39570053e9a391581cf58c9c307787ef2df2836b7d317edb12597a248e6e7596cc1e71171fd56840ea95607a5d1058adad6a50f3bc3b4935b81b48ad0629124c940b065fff1f11f5572a07198984021fbf1b01798ad418d6daab0520ccbf005bcc0b13b47ec204d64cfca3dd3ab59f3bf4db9a8c551895b3110a990917929ca76af09553ece09188ac9e8da81e157e2f80097714536f6fe2277cacf1ae61a851f8adb18173ada7759a9eaaf4a279a35b21d2b11e0b86b3a2d3b7ae170330b5928bf8b1ce55c8ac1b9b599fed5e51687f37c2afaa763ea8d936e3a1d600f19a7cfdd1930d854790485d8d89301c8165dbb5638214741e7ae45a6873b38a476c82ed2c654263db5f0fd6c84b27fc20453454623f3b1278572c1df75125463439528a873db353933e164df03d6436fd3bc6099e3ada361a39c7dc2c393d0d5a3349e38a1124ba0c0d28013426f547031825182012926d0634653aaa3621838430cd09712d18777335d416762ae4219e1dbd63e322c86b2b1e17b0483080c8f22f8965032348bcd21291db573854dc4f3648412433de71a432f7d9a50a4318b00914e9d04f49209b4704d297438b7c9f416e0507410a1a78447d2cd1487327ae469f53254cb265434fef90154bcfad84407e67565277587639559fa938bde8683738f73e364c1a5d354a68df3ba1314e481fff70b55e6271af23ea37a6d0bb093b087ee934b46e370fc6a69214d8d21b12f227551bdb92eb17c1cbf5248742a025e357442b8b317b2caf9f0028f26356216dddbc32898eda33b3e8ee2e1401282f79cf5c30f63d402c9ab32818e9a1271a897c2a1fede889211ce4561d6b023815d6f6f50d879db8064f26a40000000027843cae21b1c7e041df90f43af2dcae257343791bea45d63542177a30e16be319865f2f2b7c0cc52c6336d1272bedad17639647163b5025108975550aefb90705607968055912cf017161cc09222c0d0a75d3c31028772b137f8a530e6a8c1d08ddf5a1000b3dc334196d732d619aa126bc0dc0201a873b1999201413f3f06e1336d8ef15d7705e143c37591b2338f120aa2ba41c978e6511da3187108d7a570ce57ad208efc791040a8a46086abfca07a5a77402780f48004fffb5093bcd6f01c553540c204a5b07b3b94f04265f7f678c16025e096bf25607aea44e42b17429da995b2865ffed278fbed5301482482f653c1c3005e26b2e992f362ba758d32bd2aa1243ef145d41b493303c8513e63acede2b43075d413e6b18f1365c75fc5d7ccbfc38cfcd274524f4545ad84fb3445b6a2b3533401e269d8b1c0fc5b24c25f2fa5a1d4f4bd71460d86f18c7d53c140276990ea1680f087839560452dd871af9c5ef1b1499a609bfce5b21df23330ce2afcc0ad35e800b4df3b507d1196f169f048d1cc66fc218ee3015191aaee0154ce65a14f4e8d5036995a1020f2f865d5f4ba6564528b94f2de2c0481a36dc228f5ede28a74cfe26d81edd26286527224450c721bb472349220ae126b900e81ea7a60c1df2e2694e34b42f302c64f42bdcf62249902ff548c3bbeb4826c60a26a3c42525db5e2622538e511eb6bb03209aabf55840352e4ed456ef39a7fa3439156e6334d9f3a2368d02b956a71e8c4e14cfb94d65969f4d45c4da389361013862a764309b7e8a4931c42a46fd49bd486586ab38d4607f3499ac602ea0bfcf2d55c01a298ba04a297c10162ac3696b2ab3cd8c295cf3a625ad2fb71cf37075b02bc911a585f3399a9f1fdf552146be533bba09544605d34fe0738cb016e5eda9d69fc5a229b26a9fa344bd897defe661aaad844f8de73e3bbabbed33918d7b20d7ca5c39f97cbf45d5732b39d8e09640f96d5f1862982636515b753a5b66c3250512f316ae3a380c43219e58c94f2e55cac3e25a4af893ad7b29c4ab4836eea4fc4f089fd97d4c953ba3e787cc451bb1cc94f97a7a90de6f0fcf583eb1225d306ac2e23d0ed41e3b2ce0743b012f6638f694e12db23809333e20c030e9fedd3ca111860af1667e0833da524665e79b3ed4db51459b19fc36fd2ad14a196e3c3d80c696354fc2f541c86acd39622e4330e9b9562f1af3412c18750b26e09f109a17882f9a33b42095649695a63d0c2aa565f2048b10b95f69a21aa761243352480b6e5f3034809e2ef23a9226d35bb18e0f4d8a88c78e6c83b67e397848677393015edf75b13796724b9c756f9dfde26e5cdcc46e57846b63120b4869d98e455e8b6ae3583efa366c428de5659571555a68567f53cc23af4fba00e73442e46633e923e531c3c4bc2c2ff0602a6155f7321cf8ae2a9fb65428d3301523e2f2091ea35d4618206199100965e00d7b551d1eb0517b168added07fe60d31bb7b8fc0e7d662f1397937a0dace93c0b83479d067bb29203936dbd224b313305d2fd2702d6cd320283a1d200e4fe330224afb8003fb3060000000000cd5be821adcf9700924ea9070b64e208998b2b08815d7e10a18158115b79130e5d62a722c499ea213f17521285da600d4f2b9a0e44c8590ce0de3205a3066c04303b500400807b01ae23c30ea739f70137c19d009e1cee0063169f1071958f069015c109d48cfc014397a50033e61200281b6874777fe4743cd50b5f1af8c75c0c8ce37fcc78825e413b105b18d0534dce2dc1572f30da4da7f2a249003873482dcc07274921a125899acd211cb79a1de4f8b519b11cd51676fe3a157dbee8159610221d60c45123c526c61bbb90f91ad1dba9184e145b17452e23124cf041782ecbbb73d11ee36bff7074693310ae6f9479ad829fc903765c12736c4147047b9c2805773ce1a46e520c2d6ba3a3456813aa525a67f9fc5dfd77344e70ebcc4d0b6f5d57f756e1464c8f54440b2e88387860383cac2fef35b619f52e3f1a4410ccd12246319f273b77f86838ed0bff38d748823737fbdc32f281b23218df532f08a7cc2b813f251ec52a2618c2846427ac736d1b07ca62134ebc840a783da408e3d22b109761a111c536cf10f20715109b38200713c4360d00d00507b837f90e4a4b400de7dd3c0a832f650332c15132ede1bd275f1ee9239f74aa3625fd5730bd66101e8aef7a3c3d05e73abedc7c316595472837153f2532408c1c46853403f5148c49496c8c48265a52295435461ecc5dcd17b1c9590d906e270bdccc3a0a1d1925075a41370349a9b8020ab0d1001889a700000000781ea83680dca23f7098499b8310136e79d010fc78a3ce4eacdff376aa73a748992c86078392e16b7df275f5810b94b47a03f8646f32611c69582b496978246461127b6b5f8ca0906f11e7925f3edacd5a3fd8e967e947ef6009349a6828fd0559ab6d1e599af39258b495ec5825e5305022f22144b9d0ff4080016b428bdace3c07092f5816a522463f4ef54574901f4fe3e33d4db43e2147781b903bca51e85820caa656877cb951f272ee57abfbd15872ddce3b9ce92439aa430e50f4f43b50846a0b3a3e3c6624c418da24396825879240275ca487365b79f6335b27337540bd017c408b196040489a2640275fd44016c36c3f8165ca3f2e85eb3e78791e3e25d6f43df44d8e3d914d0439fa72233bb44d343b51ec353c065d3d3cbb29053b1065c93a9dd8653936c24a41103d9540ff971d40de49652bd07d635a37c6872b77c2135a243c294ca7900d20f8de67419362412686e1f21e0ca6bc967e1fba98b4dba19612ba0680974e12a55a43399e797cf1633d432258d0bb374ee2e441191bb35d443b756b03f0e6a40210f8b589c432e1b0028a64a505ef7d894fadcc80e561308720fe34a233d63eb0e44552ad0894bca0ea491b947084518d76a33d8787e4767a8c197951f6afd355e443c250d4c87c594d9e15573b5c8d5714b8d66fbe92e45daeb6dd56d933cb5780d2115ab374ec5477fb214bc761b5b381c4dba68227e79a7ba7be92116837b16910bda0ceccb68a583b138dbd16d88fc8765e8ce3d139af818b8ea9708f547e213580421de87f3e15528d3794373f36a2dd96030b073f4e2c42c6446e2ba43c1b4f703a77139230064ca925c85b548c688405680baf9a89d9b55660c7e1b04f73af6a4a7d8c7240b980797651a1f37282852365322dfa64e375eb5eebce784b191fbe407a77ad2adda0f7278c58683de3caac2364e743462accdc454ccf94216ff892399e910f443aa6652cef0a6b2b16a226119d6e4d110051957b5001317922001c739a3cd4729b3f125eb1924b4b0bc14c2a5dc9389f22552d9aa7bc6f95d9832296d9b11995887034856a7f6ebedf7dc4bd6251f891defb1d919c66c9912d8c008ed962698ec36102878e06088e6b6e7f86ea568b8d0c80b38b16866e7d72f99c7ccceabb7b8718ad7ad34ac36422951a2cc02a7f63c4bbb634554b607683c65920c502197a8ff4d674832e8f6e7b8c95428d42cd41c7d2ee2c90d8fd16a3e62f61982b515911ff0771a6425975ec02ac5b4a7a5d513119944e97ca234833524424312e611bdf55312fc8b7c23865426c0bfd828b795abc5369e05521620b8f1a5e3801d05485e1dc4ab4b365443490193dbadf363917382b3712e9d9315f7df12bace2a129610e4a74d5225e6a804b3b602b37b755d94ae14e0ca91d43ed623539fae074302ba5c526908d9869f15865690889c450df10102257ecfd0881183c1e88b7451924c88a0626b8851a332f3d122db5510d5f9df302ad9a7d1d27fdc10a46fc3d13a074bb62e7d46c3a1fe4f2271fa0b30285f5a309982c8e08ec1cee056727ec7184a9130f94936a6ea8e1bf69ad964e5e74d42578f5a37357c79bb54f429dc9360a66d13164f2c82b59150225411d5220e4eec41b1585d53fd0b3a83e3590314d313aa0481f336e46c7983936dd83357357b06967e8f0b160520ae55c51abf256c20889542d1f066d339b7161ef5b7954b69a4e4edfb1f21455923500579c2a50578a476cc75ae458ea840a73b1c23c6ab3c28461a65f734c869980749a8b246e17d9aa54769d7067657756528e9ed64f93f0026055ac825be1832b5a8182386b60a080663de3257698c05b7031d5ac6ac1b25c63aa72fc5dd6f90658a20025547a665848a3dd740c4b71be0906dc16798ea9c57528e79a768c5ac770f88f037ab40922754651b37169f1f87726b6937359abc6706910fc6fe2ad926a953cac65517ad56ed7d0056752e5b46318d0b0601763506ccd522e606e9a775b38fde655f4da0d493081a33e743ee801de1d1d1a8c1cbe2682c8131dfdb0f51a60bb1204d02ef10799769b324d6d312beb42f72743bce81b317f542e1701fd2816bd5315f48b50497d96cd4db56fe448c19bc4471c4254517e432b4d00768040410eb13e82893038fc6cef35a7f16a2f67dd331c0c82e8000000000a65c80673a896ec029afe01745cb9c26bd05a1d65e0996b64a03c8e655c427464d82431657d53096496287d6405f4720fcce189116b455c10a7851f0ae80fba789b08ed77639379742cc13778d572997172480b72a5e81e72864bf16804da9502cf341b6df5374464e4584c6d7da4c6647009925c380ed4538eaed54fb3e5f96edb4669771edf7d767b00fa6d9bb85d7561ddf30ee13e5272cb1b82729ab73a6534b64a60df433f5fd06c6e43957f213dc6b420192c0f9a1d50102d38e40ccf3338373a24471f9e15b917fd78f763e66e655c634be7ce5d5c974a22a150b9291229f1d9e1bb5ccc10613d319c10b1a03fda52b254eab85486d2b68cf8baacdaea0ebf2f7359ee6b2312bb9248b9b958d3fe72332ba5db277a41b2a0bf47629ea85e820acd1cdcc0f2f827b9d7d590715816862a6caf5c3a1b4a4978626cb28f9e0b3edeead5dff6740cb331a4516e15bfe18f216ea50458bbcf538607b2a513a73c3bd655eab769abff83adbcd3f1d89e6a0aa88a147fd4a62daec2da5a0c1c1905e80ae59d2ece8f3bdbcb0510b1397cc8582c5e5a9f10d5610cda2dff264f07de08124a7ba6d033360d762ff524051de673835dae37ab92976ba7bcc52e462d00064898d497e2e89a1fd34593e556e6ef4c69d43fc2578c162a56fc688c0dbc91a8db57c9e67b851b9a767362f9db1686e5ce7b37378c8cdc4cded318e31e4a64ddb4181b777f74c0f3e220a3dcea0b5f6a791f0f3e613baf2bed7bbd8442b43af76da9f27f9258612f2dc0b5522ab95090e8b69fcefaf4e24141c9ae84b79358cb1865427c17d145b2dfa12818231b91b4f540432b5aac4984280d26adae83de5799dcb59927d16288b54966357baefcf2eedac3d590f7327add73aab839c43d6b5b32dad4845e2da63bab10bbd044d96c1e5942cdf2d0dc3d767af701493d2bd5bdd1dbc80695b5b524ed6b14131a8f16432ec86e2efd56147b5916e32d31f09655416627fb63d76e9d6541e4c6cda5df7d61e5ae4a02f8c3d39d89ed235c8f9e3d4cbe2b56d5ee78c93c8d9565c6ef52a12401d69895842d0b5ed5380d2c5fed8f8670ecce2269adc13fb6a8e4fc1becda8b2ba31001583ff78664c7aa8b5770dbac97ffb6d517277e41a4331787476247ae6041695c97f16779244dc8719b20f4c0679b3dcf4c9d12fee19c9f481ca45e7bd8f499ceb213af20a80c777ac412e7038b79d14127bf8368b4d697bf330e24a25b3ced30e1bb3644c6707542eedd4cb641b318058b56a458c62488715b77a6e58a80430713b22dae09c5be1cb0a243a93ef8788a5f270cd8cc2202d18980b20073ea5b050c05558349913f140167ec57e215f8ab8e7648908f6f60637e51a8121a0fcc374aeca06e1ff430f5a90a464bfc59b50d29c2489521c47a33fdc716eb41ce72c1bc01a9df82007512697adb0246d2c3998be0e7e1db4dad9e950e4ccc24ab597d3d3f2bb95d6aa32e9b554ac96f7f92e35e484b26f7e6d04d49fe5cd30a787a4f5566605728bf06aaee300c921f4ed8ec8224e0e61367571370fe2d9ffcbe4cb87c0b8e1a838d07a14409e2773cb06fcbae87325b31ac18a4074b5cfc1f276247c53fe393da5a8902b43b70ea4800000001e082e86470a462449f982b86036e2a30c31aba89dc9fb875500d08e841fa11257aadc2c4497f0272f1fc1ea3c29333002fc25fce6d94b54936f8be3b6150ba1e039423a5806376cfbcb0d19c7b561725a49cbf75250d0cefb9c4152bd604718ceac5908612c02e0aa19742853859ea666fe8608ed386373cea9d77977a26f6adfd98d32f1018303b84097a6b800f1f1b801765114396720b3a3cf6a76b65627017ca0193ca3c8322e70833e8d154467ab0a07480e57068c93f504ebd5fe09b5299c679f9401f915ad312f45400132d230cdd3f4f6133b64d18f8e5ca713ff3279f69ac65a6cdd7a282cac3a8ec69f3351d31f7299167584179546b425088345101e65e1aa6a23e0b889bf11f5d5521eb91a65b72291b46103fbfea65a0f81143b4fec6e501f464ee4cf09b5033917ca02ef23fa69d8404ba1bc79da77a09b221d9917b47aa37089c006d615450e71ff1998ab652620f77f885052ed54492f4ba8dac7dda0b8fff620c234b20029e63a414dcb7381b259e2ea7b8111976c8cc3b25fe7e54746e46a0a0e4ce28c895c2e87065f3bd91fea73d959f6ee6e4bf621d123eb6e0ee97468f1bca5a5eb2454d188a09c80c78d2b259aaa55a93a04e53b765a29a12c5361caa8a6d804ebccee185594127305425984b289935874ae5bcad946dde576d28de92a70739fc64e0df98b5f178b07a8ca25cf6bf4eb432aac3406570b945bebf6e7f8762150ae953896b77acb3d80aede5f50f54a19cbdc5c184ed4f72b4c6eeb188ad1c5a50d27a0cc912a744cc844b58d9bf942b668c0087e2e40000000208dc333975255e08fad71a078968109164f42b1c1d9c9826db9eca2ec410ec4128e3d196b032f2946cf743f3f5290578a2b8062d638206045b9404b5ea7830dd2c384e77d300603049c0c1201cc0ec017e86103eae0a2902fe04b5442c027d18c538785c9a668944d4c014bd2b41728a59cfb3daaa90a0ef779a16cee87e6ed61f4fa7fc5ea34697540a78ee77d2e152ad3bc4a178ebc6a3d804c5424cccda7705ec04d6592c29962ac8925dbcd91e2691bc45e86f564ae54668f4cdc7d23b6245f0f3f116f7b48b4630d8f9be581d61bc9d0666a925b97ab6013256636ed48154c54932a92211ba5180afdb323458be5b9a943a900bef550f80ae49f761d613cff815277543b249f7070a9b33177c276daf765c7cbf40abcd0a8952a58ea3f1d6f826760ec18a815f241377c79723aea9d043d1b830810e41d92baebe921aa5c823af0e65471484041169b58c1f791c1e2b88438c28bb2811283ebfc233d37aa15062f280e84b860f95ab1c26910da836b52b38351ab0484dffc3e10c3a0ac1f65453439969c0033d26c1022e8b5801cf5e664d5a3c8b191055a3f0c1b347dda6d3510470e79e153e833b17600864877330c283f60033e9c0d2a05569e3037be3c44e5248010f9de37cbb7bb9721c88aa578af47065801db65fde20125de0185373dd9645726d47ae6d339c8e7110897f6f69eb57685f6e82aa2b85d591e40d438f9e79e18efe2c2483cc71a28eb7059f835cfbcf7ef19fd77e2732fb802abb1c7f7067017f136a6e7dd0c0ed8321065f7ed84bb97b51f55c79185d737920a55e82a0b62f8218110e8ad0e225834bda478231aaca7dec421b79101574a8e2408ab23b807aad585a11a2a12b2f882d2927838807007da08d98622613e057d04a5067aee079762c98816a8ded765977d419926ade109258e01c8f07103fa7163a22916f65078fc833988dfc934c8dead82e7d6085de8a5ed8f48a448fc07a3c888e74c652bc56a46d1894893d9d8ee7f2ce64c0c84e885138809961ffd68307fca3603a03738aa65c9783079059681153ae62064f3d649ef9305faaa4498cdd8995871839615f81a44d828c6dd272d5a632642d50af5db96628646378ff5920059f57bda0775e0941b35cba0f1c569391dd565b28d45654fa90564fe4a13564be4c2f6a7e6e4f1b07814393a7ca364652002a9b03a8178bbf561e7e11693d09924a3c2b1eb949926f08415792382dead5a74ea8c39c48905a463f529f33362a7bcf2889732226b6e3e151f843344a716160453d9c274314a792244ab87423d93998142f6330213de7a019c724060f970a370d51ce1d094feaa8223f061a2096b13018bf9197110f789f1b9238963017d7120985417d042df97f021fc91d30b72ad70178e9214e5277ef4386808938ed163c531d410f4bddd1e953e50214554c10fd530d9a632e95b5670000000045a1df9353a6f1564798c7363de27c763ef85e0f4e9a85454c8274af457ef05e43a08241558b2d28535a87e63d2e6a8c383d17cf3b03a7f6339b0de528b3f3a71dbb78711374050254f4fe015326dffd49372bc04c2fc65153c9ae3a4c044b3a3f5eae9308bb27843f60a171313c589731e4debc421e9cd145fc1d02374b55e64fb2e14e4e682b2c4a58376d4641cde6311bfb6a2a37ef4a265fad651dc15618123e040b54cf7a0154aaa39d535825e42627aa4414ab8a8452412568552887d85011d1fc001f64db1bc0712a31a03a112b9d447c4fc33f4148d60b60426ff82740c0cdc55562fba4237e124e563ffedb55c8c5741e5d02b11474824b55e1b6fe450dcb91393842c12ee63aa128466f9d1c227fa31a2a699f50d41b964a45fcd8191b66594a15546e44bad0f9141c38823e41a39a378ec10e310b3b642a9ef98535561588290ba6df3fdcffee5507c4f651e7a1bf489d65633bbf0799338562a4326d46d3280209e525fc2be233ac90f62a1d685348da052b40e8aad63eabdca73c4021f137b33b212eba997d24d96b0319653e53557f823f54ddf771538609b4525b4d3c50bfb64c48e502cc3e84a11e38e6a856391be768380b71366455ee1efc84cb81bb703f8afa2ce7ba0e2ecd12ea8288636d71d4c204d1127a6c1be2e1a05df225d8ce339866f1f9737e14347ba3fae228dbebb3a1daacaecdc79aed51fc4d81f5126bd1b3bc06c0b4656bc401a0969de4d95832caefafee29ad21ec68a26dbc2c838abd9885836b73f5cc0f9a21c39203d56a52697b57e85ad8893eb1bf5a6784e53cde1706bb801563278569c444d2cf1ba55a6c3a4bfcab92da653eb064f107ed73f0465af8b0d3ee4a27ccd15bb8344afe7d91c1fef91475c9bd4d5b8a74eab8796d9eda713d10821876a4ba5262b5d5a38221c92f1152a8dae987aa095959c4384f17a51eaf6142813b3d1ad7640a12c3871c53333a6430a12f5c6ac9b145110d6429cd99d940461f74cfb105c48d83991cf84084d1ac8d5f4ad4be5e24a6a640c756704b5186973f2ffaf1633ba81d6e56c0302816bef2c8c3584a6a321d373281f56de3a2433257c0e4e9a4d4a271306648a202141bfbf33b2577401c52ce6fa4a6159081a02e8cc8d52f7529e2052c441400000004298de009b6bd00ee6c13c261e42b46ba231fd4719a257edb26502daedb76fab8f698f6c9b2634c0a4575d8891d2fb02141d6926f66092d34f6d23e897e1544f0569a4ebc849344c9fde1c9036fd4322f4fa43365992b5ae7f2142b2bdc1b0eb66811cfdacaa74ead508651521ee7819a3fc5d208a9309d794547c232078f4ca3b57b86a5b3943fc668e97c13d5a333124fe3480a6bed9c0cb38b0a3d06938297adcf65fb9873c8eda4bc0c86e6ab122c2cc07beb1e80e4c03cd95af96b94f63b6647dd6cb08a322a8fc579f48780be663cec4926ddad1d57a301c48e85f5dae350fc615a9fe85fc23343a11f57824dbcc7d389257f4196d2ad2e565ab93142743adecbe59b85f2497704c78d5759ab03e8de9de0121df39822b6d7784f44ae1d0ad45a0b4decb3f8874b586d45caaae7732509f3d649773725b2e5a977e5a9c32c1035fbf69821267344dc9cd673de53250c8a751200ff6dc32c96f5258595610804a7baaa8491411a781262317e773012f78d306962bbe1179cd36063219e5285443c25db3e1c38e68eec0fe4538837a1c114fc43282954b0197496b19be52f9f30c37ce351851ab0c2eba9854da845d3fb4a0eac730afd8aab7121fb59cfcf9e230a00b30d63a8c937ec4842a36039cb7c3a357aee9402f3a41dd5dfc31215a93edeff39f6a38c7ac9b658ad047938940a015422f13fea533b32e2435fddab8af63648c98afc73401170cc8d4fc465432f57aca2df094afeefd9e9f14aa97c75de46e43c385f764f9282bbfedc0f306018252b6bb39df46c645b65ccbc36b1be6a2492daa19b73a98fc921aa6eb905731a2cd1e27e007604aa487f84179523e99f997ae7fdb61acd03f2269a79eb4ba20397a5d54d7e36d17ff449baec808399d56af9e0eaa5b0d81c1ca7e063e8f5da2e2b58cf6b9bb1d7895ddde164a1e2c563e3d1e6b89258e5827550e07bb3cfc40f994bc4c0d27ebb1d5610e3027671e76ca6d3e1f65d00b0f75514e2755212bcfec69bb9dcd6ccae139bf5e57d136fb2a6cf25dbc7b1deceffa102c57d6c03d658edf3d2ce89ebd01b7f99a9706dfae594e219d88d2fdbc335c68ad63f53c6c5e2c552b566aa60e6cc846add6b7c36dc4d9a57d3c475e5d232692ec33801b8b4cc8c7ce45574afe53c453bdb1bfbdbd22d241de14d1faae054c12cd05474fedeb14739c5adffcde6a99c75e0927abad1965849bc0a7208e2f800ffd24740a5e3260195de5ffa58d3bd73e1e353576ae24ae7abbfedadd0b90a303ca1d42687af1adbd8a2ad55259c1be2588f1c10ef8ed689fbc8128b71bea526f1be67e49a95d5fb7b94927172bbc3ace69ff6f7498f2a5827cc0f3dd199d7af8090ec6f48d86d0361c7ba449ac677ec6cc4af6d14c4113eb6ba7b5a6c938336859ac786338f9e95ac8eb7f6cec3eb4740a9d7de8aaf86429a962763e0959c307bb56b25a7a09d9e25be2ddb21bea14306b64871cb9fbdc7c1ac44fc61b2438b95b1c192c7abc0cd43db3c477dce6ddf85db5dafe1d8216a44db2c29b4d6edc453c2138d35a460b9b39aa2aec48cca04a0c365a388b1df1cd7bc2298d3a8c11d9bbd15cc0ed20deac7c3e26996b85fbc92c86abe48c69ea856c602ad47c43af6d4d9d9b60ecfc1d242c2058581dbf13733d73ce415d2722592cd9c6332c8c1813aac2e087892aa6d4baa35c19fa91102bcd7584990c07cb80bbafcaa85a8425306a7481a0992d07cb195d3f1d5cf9fc794ab2ef7ed94d328e29d55a054bfed89f4be08afc9c3bed4b1c0df8100befb4451a93c357093d201f891ce98a48ca15f2583d4f21f6bb7654870824663868a6a007d41dc4c6d7d77336f3a421378e2819f75c6c612650a2c55828610eb6b0f3043716b09da6e55a8d7715eba6f6a86775c6047249c5e83d0fd60a1bfc85f62489281f3c97a7431ad7273f836ef7a5f2ee179c579af61cc039f6f51e68a65eee23865d310a36ee1a7cc82615caf6cb286c464bf73f960232a107ba6ef5e7ec4a50a7dbb25d87fcdbcd87cb13ec767f8ef9766e639a75d8fd050458eac543d43f49e48f7242c5c779ef9587785534fb4feba44fb99d55d81a13938f20c0052ff1ddf5c93d3dd5b850d25462fb76d32ebbc8d49aea14b3def3f703ccb306e37d4660e35abb9593582f4714902278845f05f40348f2a09505ba2fb4e2139444f3eae5b4d03430736abf594345961cf2e7c6ecb2dc0d1d41acd00e00512f3762152e6342bd58a5e0e28c3ef25141ad82207133012c911611d3c17171d105776009dbf110000000011243d33c88b9eb0d844553d05ec230f6641e1161c59db88a6b77d38447c8aca4245cbc148122ad53878912540f8446b41505e22af3a8eb10eca98bb886d799328436aa1f5220f01aeba10e7f14a0884cd9a62842028694621602012d1075ee62f88359a13d440eb0c3c2207012e290f8774eed07be0ac0985db91901e3139caa6b1aa0ca0cf8c99781d886aee2ab3230d37c35f185c5b89b0b992228085d799e1822e2e5820515919d7aa0abc57a1dc575d93a7a28ca7ac4314031d1f089f60da46049f8cbb2624d3cdd4412f997a2188d09d57604442930bc21fa715300f2351afd882d0a553067a50bc7a2ccee4eff0e7d951f117bc0ff064bbdfffeb65d03116192e1144a0316cf5ed9c8b4bdf2dde5a59c10c72cc86f23896334826c0b01ca16ee574f848f52afd7a5a8955480f26caa9275e2654a89c2822a018b1a014d85323e8a36f0233251a439b81288d7c8e71427e05ab49cfd0f8c24d967d0212691e8946930eb9980896b411ade4a7dd772b24c93812c9255e29ca4919b01fa2480bf949a23a82cd5e1173c8066d7bfbd278ca489adce04995640da21960de404f8c20443870df3f2f334080d30817bfbe82a8afe5ff48c54f78e36d22e059946116f9320e08b399324a45bbe60ee22d1f9f40916699af1887a3889784238e59021f4528f280ecad65ff46fef9ff5e315297f2b145127e490aa22f4f544bb58007e232e3365c105165f51078f809a308ab960664458036a2422ba2c820915f75a9348abe199d24547798162280a7910114a3de5f489bd130fe44b9ac2740dfc3f93a910013797487964c2f042a2ad8862123a64d110784e1e2082f9ed2b24110b7e312024d22c79029a2c87480717f1e83fafc91641fa5312a111241e621888bd068e04431761fa22854eec9114bff92a489caf3432456f9bb2f22c3ac03d1164cfd80c8af6edb10454c2e9a8217fc660f0fb8648888842c243b642d309338213c7ad31109b203da48590fa1a64203b872b20d86fc111051e3f46481bc8b7464082559172039945260ff9b96c747ceea115a40d49fb3f20d26cf01904f6e9eac80f1b093c4067ce0a81feed629f8fe09212687e34548f43eb08900a1fbc9d1a20fc4521b707d4fa6e36446309806225f22470912542704c886be6b9444d79b7db220260c4710cb1a6e0c89059cc7844b07e05e22287af2e110900ddb087dd1012a4521f310d22b0b4cdc91501aee888b09eea784595a180622bc8bb03916c93c59c8b5fd3b5645ad84f2922d0c81cd9160a5b43c8ad5beda444fefbfb02192fdb718f92aa49307c21a77163d5b939991ec8126058f908771ac7b0c7e6163d00d652c1e67a38278f1c2b974c787ac3a523be471cb01dd9430650dfadb1df06b64764243cf8cfb5b1e33a87040ef73658f0703cd8f9438146df861af03c9bc8d762ef65066e5fa56c33a17d17219cc5dc508c51e48108627fe9a8a311bc42d115408fde20a9e84539054b58022e287aa9650144ec8a750a2635184c4badd3b3625b5bb7c212e89591988c36e038846563dfb023271f47410421c35b08282562e841375892c1e3c3fb6e0f11c3a7806f813d6c43c723dc721bf71a99e0dfa151bd06b624425ba2c2b9b5b49132286286582802aba2c3fd159a0404c95e000000000) ((PackedSmallAxisBook1.atIndex 7422 16 16 4 12 0 0 PackedRepeatAxisBook1.p0 PackedRepeatAxisBook1.p1) j))) i⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace FareDivide1
def piece(F:ℕ→Bounds):List Bool→ℕ→ℕ→Bool
 | [],n,x=>inspect F n x
 | _::_,0,_=>false
 | b::bs,n+1,x=>
  let a:=F x
  decide a.ready && (decide (a.l=0) ||
   (decide (a.coarser (F a.l)∧a.coarser (F a.r)) &&
    piece F bs n (if b then a.r else a.l)))
theorem glue(F:ℕ→Bounds)(bs:List Bool)(n x:ℕ)
  (p:piece F (bs ++ [false]) n x=true)
  (q:piece F (bs ++ [true]) n x=true):
  piece F bs n x=true:=by
 induction bs generalizing n x with
 | nil=>
  cases n with
  | zero=>simp[piece] at p
  | succ n=>
   simp only[List.nil_append,piece,inspect,Bool.false_eq_true,if_false,if_true,
    Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨⟨a,b⟩,c⟩
 | cons b bs ih=>
  cases n with
  | zero=>simp[piece] at p
  | succ n=>
   simp only[List.cons_append,piece,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨a,ih _ _ b c⟩
private theorem n0_root:piece forest1 [] 16 0=true :=Kq
private theorem n9_0:piece forest1 [false] 16 9=true :=Kq
private theorem n9_1:piece forest1 [true] 16 9=true :=Kq
private theorem n9_root:piece forest1 [] 16 9=true:=
 glue forest1 [] 16 9 n9_0 n9_1
private theorem n422_0:piece forest1 [false] 16 422=true :=Kq
private theorem n422_1:piece forest1 [true] 16 422=true :=Kq
private theorem n422_root:piece forest1 [] 16 422=true:=
 glue forest1 [] 16 422 n422_0 n422_1
private theorem n605_000:piece forest1 [false,false,false] 16 605=true :=Kq
private theorem n605_001:piece forest1 [false,false,true] 16 605=true :=Kq
private theorem n605_00:piece forest1 [false,false] 16 605=true:=
 glue forest1 [false,false] 16 605 n605_000 n605_001
private theorem n605_010:piece forest1 [false,true,false] 16 605=true :=Kq
private theorem n605_011:piece forest1 [false,true,true] 16 605=true :=Kq
private theorem n605_01:piece forest1 [false,true] 16 605=true:=
 glue forest1 [false,true] 16 605 n605_010 n605_011
private theorem n605_0:piece forest1 [false] 16 605=true:=
 glue forest1 [false] 16 605 n605_00 n605_01
private theorem n605_100:piece forest1 [true,false,false] 16 605=true :=Kq
private theorem n605_101:piece forest1 [true,false,true] 16 605=true :=Kq
private theorem n605_10:piece forest1 [true,false] 16 605=true:=
 glue forest1 [true,false] 16 605 n605_100 n605_101
private theorem n605_110:piece forest1 [true,true,false] 16 605=true :=Kq
private theorem n605_111:piece forest1 [true,true,true] 16 605=true :=Kq
private theorem n605_11:piece forest1 [true,true] 16 605=true:=
 glue forest1 [true,true] 16 605 n605_110 n605_111
private theorem n605_1:piece forest1 [true] 16 605=true:=
 glue forest1 [true] 16 605 n605_10 n605_11
private theorem n605_root:piece forest1 [] 16 605=true:=
 glue forest1 [] 16 605 n605_0 n605_1
end FareDivide1
open FareDivide1
theorem audited1:Licensed forest1:=
 ⟨n0_root,n9_root,n422_root,n605_root⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgPeak:Motion:=
 ⟨3,(14875/1000),(179983597752/1332089297027),(95307986/24914673),(2677256016561/1332089297027),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgPeak:DualRate:=⟨1000000000000000000000,3825375753476676173915,2009817226620007093175,2154668918628656253043,24494532,9686054913552017,22587668,5981749139843208,1072072072072072072073,182710656965455190289,343813906404146902318,1061⟩
theorem okgPeak:dgPeak.Valid mgPeak 100000000 (1002473/866200):=by
 constructor<;>norm_num[dgPeak,mgPeak,rat]
def mhPeak:Motion:=
 ⟨4,(14875/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(3569674688748/1332089297027),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhPeak:DualRate:=⟨1000000000000000000000,2948533260194212332748,2009817226620007093175,2154668918628656253043,31778780,7465843073512290,30116891,4486311854882406,1072072072072072072073,243614209287273587052,806897323427407471520,1000⟩
theorem okhPeak:dhPeak.Valid mhPeak 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dhPeak,mhPeak,rat]
def billPeak:Terms (14875/1000) where
 g:=mgPeak
 h:=mhPeak
 gl:=dgPeak
 hl:=dhPeak
 gc:=by constructor<;>norm_num[mgPeak,baseProjection,topRate,Dual.V]
 hc:=by constructor<;>norm_num[mhPeak,Projection.lens,topRate,Dual.V]
 gm:=by norm_num[baseProjection,mgPeak]
 hm:=by norm_num[Projection.lens,mhPeak]
 limits:=rfl
 amount:=rfl
 gv:=by
  convert okgPeak using 1
  norm_num[Lens.cutoff,baseProjection,topRate,mgPeak]
 hv:=by
  convert okhPeak using 1
  norm_num[Lens.cutoff,Projection.lens,topRate,mhPeak]
end Iris71.Certificate.Interval
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
def peakRates:DualRate:=Iris71.Certificate.Interval.dgPeak
structure PeakRecord where
 A:ℕ
 T:ℕ
 witnesses:ℕ→ Witness
def PeakRecord.checked(o:PeakRecord)(r:Range)(M W z:ℕ)(root:ℕ→ℕ):Bool:=
 peakRates.check S W o.A o.T &&
 decide (sumN r.n (fun i=>(o.witnesses i).x)<r.n*M) &&
 allN r.n (fun i=>(o.witnesses i).test r z o.A o.T (root i) i)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{o:PeakRecord}{W y:ℕ}
structure PeakSource(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (L:Layers (value M))
  (I:Finset ι)(w t v:ι→ℚ)(s d Q z:ℚ)(F:Motion):Prop where
 origin:baseProjection.TightSource N C F L I w t v
 lower:EitherPane N C L (value 215000) s d (value 170000) Q
 tag:TagShadow N C z (304/100)
 rate:peakRates.Valid F S (baseProjection.cutoff F)
theorem PeakRecord.bound(sv:WindowSurvey N G C E L)(h:Valid r s d Q z)
  (src:PeakSource N C L I w t v s d Q z F)(hZ:rankTest r.n S root=true)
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
structure PeakComplete(r:Range) (M:ℕ) (root:ℕ→ℕ) (J:Rows):Prop where
 rank:rankTest r.n S root=true
 ends:J.z 0≤215000∧r.top<J.z (J.last+1)
 lines:Every (fun j=> ∃o:PeakRecord,o.checked r M (J.w j) (J.z (j+1)) root=true) (J.last+1)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{E s d Q z:ℚ}{F:Motion}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{J:Rows}{U B:ℕ}
theorem PeakComplete.ready(hc:PeakComplete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:PeakSource N C L I w t v s d Q z F):
  J.Ready S 215000 r.top I w t:=by
 refine⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide:0<S) hc.ends.2,?_⟩
 intro j hj
 obtain⟨o,ho⟩:=hc.lines.get j (Nat.lt_succ_of_le hj)
 exact PeakRecord.bound sv h src hc.rank ho
theorem PeakComplete.moment(hc:PeakComplete r M root J)(sv:WindowSurvey N G C E L)
  (h:Valid r s d Q z)(src:PeakSource N C L I w t v s d Q z F)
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
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def pct (t b y : Nat) :=
  if (100-t)*b < 100*y then b else if t*b < 100*y then y else 0

def earned (x : Quote) (a : Lot) :=
  if a.steps < 100 then x.earned a else
    x.size * a.weight * pct (a.steps-100) a.denom (x.one a.slot*(a.stop-x.time)) / a.denom

def score (x : Quote) (s : Scheme) := s.main*x.q + (s.lots.map (earned x)).sum
def lots0 : Scheme := ⟨761987251,[⟨0,5050000,0,2360994811,29169213091625781⟩,⟨1,4800000,0,1985284044,30847894753358726⟩,⟨2,5100000,0,252303381,48062856887915000⟩,⟨3,4950000,0,77254767,46587027096065000⟩,⟨4,3950000,5,5325755065,18512894770020000⟩,⟨4,4100000,2,746124307,19256384519820000⟩]⟩
def lots1 : Scheme := ⟨552060542,[⟨0,4800000,121,4506927094,22249769117835000⟩,⟨0,5000000,7,3660567651,23220315208035000⟩,⟨1,4800000,0,2382751032,30008359828691330⟩,⟨2,5200000,0,247000805,50583466873315000⟩,⟨3,5150000,0,78087995,50076110134365000⟩,⟨4,3550000,4,1171530563,16530255437220000⟩]⟩
def lots2 : Scheme := ⟨506685097,[⟨0,4950000,5,4973869404,22977678685485000⟩,⟨2,5250000,0,240850110,50485111637010000⟩,⟨3,5150000,0,80102066,49482428188410000⟩,⟨4,4300000,124,668115668,20247704186220000⟩,⟨0,5065000,0,1344217404,23576538758467211⟩,⟨1,4465000,0,2761462191,16465533322294639⟩]⟩
def lots3 : Scheme := ⟨462293581,[⟨0,5115000,0,1605170520,23866176897917211⟩,⟨1,4465000,0,3857771056,15187077157014653⟩,⟨0,5050000,2,517942097,23489690440051945⟩,⟨2,5665000,0,220114266,56865181901075556⟩,⟨0,5115000,144,429302895,23866176897917211⟩,⟨3,5465000,0,73973283,51592639439250000⟩,⟨0,5115000,6,305039317,23866176897917211⟩,⟨4,4665000,2,114614861,22056862577400000⟩,⟨4,4365000,150,78486358,20569883077800000⟩,⟨4,4665000,3,308668657,22056862577400000⟩,⟨0,5115000,146,1109199284,23866176897917211⟩]⟩
def lots4 : Scheme := ⟨445938265,[⟨0,5100000,145,541269445,23779285456082211⟩,⟨0,5165000,0,1200124806,24156419011407111⟩,⟨1,4515000,0,3068013674,16083643718648228⟩,⟨2,5765000,0,215590149,57375010859760774⟩,⟨3,5565000,0,72359264,51824594842950636⟩,⟨4,4715000,6,46547236,22304692494000000⟩,⟨4,4715000,144,742843751,22304692494000000⟩,⟨0,5065000,5,632800876,23576538758467211⟩,⟨0,5100000,2,101463745,23779285456082211⟩,⟨0,5015000,6,183682526,23294514848592641⟩,⟨0,5165000,136,638472635,24156419011407111⟩,⟨0,5100000,4,287248221,23779285456082211⟩,⟨0,5165000,122,1386084502,24156419011407111⟩]⟩
def lots5 : Scheme := ⟨436072783,[⟨0,5165000,0,1566223321,24156412609168650⟩,⟨1,4515000,0,3122246331,15823873413189878⟩,⟨0,5165000,142,1046740631,24156412609168650⟩,⟨0,5165000,146,333757481,24156412609168650⟩,⟨2,5765000,0,215554364,56225186453536842⟩,⟨3,5615000,0,71601520,52180059903180678⟩,⟨0,4915000,2,118132745,22807833119700000⟩,⟨0,5165000,126,242544912,24156412609168650⟩,⟨0,5165000,132,1001162139,24156412609168650⟩,⟨4,4715000,128,254359461,22304692494000000⟩,⟨4,4715000,3,395146548,22304692494000000⟩,⟨4,4665000,5,190317649,22056862577400000⟩,⟨4,4715000,145,105520783,22304692494000000⟩]⟩
def lots6 : Scheme := ⟨429854028,[⟨0,5200000,148,196996224,24359284790831115⟩,⟨1,4515000,0,3292104773,15685959151518953⟩,⟨2,5815000,0,213225910,57188986199891133⟩,⟨3,5615000,0,71921597,51767382825874276⟩,⟨0,5200000,142,322438981,24359284790831115⟩,⟨0,5115000,150,746293489,23865864152913120⟩,⟨0,5200000,136,613680552,24359284790831115⟩,⟨4,4715000,6,744897468,22304692494000000⟩,⟨0,5200000,118,3116731549,24359284790831115⟩,⟨0,5200000,116,1010452147,24359284790831115⟩,⟨0,5200000,120,474100775,24359284790831115⟩]⟩
def lots7 : Scheme := ⟨431999741,[⟨1,4565000,0,396747874,17124850983250692⟩,⟨2,5865000,0,211122730,58263102193092993⟩,⟨0,5215000,140,198503910,24439316485105323⟩,⟨0,5215000,144,444323666,24439316485105323⟩,⟨3,5615000,0,71809827,51581382174000000⟩,⟨0,5215000,118,714250376,24439316485105323⟩,⟨0,5215000,116,2163033513,24439316485105323⟩,⟨0,5215000,124,494691203,24439316485105323⟩,⟨0,5215000,128,2413452445,24439316485105323⟩,⟨0,5215000,130,202087317,24439316485105323⟩,⟨4,4715000,146,56682824,22304692494000000⟩,⟨4,4715000,149,23149728,22304692494000000⟩,⟨4,4715000,145,39682224,22304692494000000⟩,⟨4,4665000,149,733178938,22056862577400000⟩,⟨4,4715000,6,211556257,22304692494000000⟩,⟨1,4515000,0,2328681805,15568043517850692⟩,⟨0,5215000,0,12147342,24439316485105323⟩]⟩
def lots8 : Scheme := ⟨428845222,[⟨0,5215000,126,779967398,24419398786176369⟩,⟨3,5665000,0,70764164,52078069722661185⟩,⟨0,5215000,114,856011570,24419398786176369⟩,⟨0,5215000,132,1308679893,24419398786176369⟩,⟨4,4715000,142,672767518,22304692494000000⟩,⟨0,5215000,60,586048345,24419398786176369⟩,⟨0,5215000,142,109459763,24419398786176369⟩,⟨0,5215000,145,595572713,24419398786176369⟩,⟨0,5215000,140,84493682,24419398786176369⟩,⟨4,4715000,16,204058203,22304692494000000⟩,⟨2,5715000,0,160648199,53306326663411185⟩,⟨2,5765000,0,56584248,54629532591694542⟩,⟨1,4515000,0,2879974225,15436042723852808⟩,⟨0,5215000,118,1496003695,24419398786176369⟩,⟨0,5215000,116,229715601,24419398786176369⟩,⟨0,5215000,120,152118356,24419398786176369⟩,⟨0,5215000,124,514250851,24419398786176369⟩]⟩
def lots9 : Scheme := ⟨426338142,[⟨0,5215000,0,566840241,24391267231848450⟩,⟨1,4515000,0,2915720316,15323112885212937⟩,⟨0,5215000,142,530249417,24391267231848450⟩,⟨3,5665000,0,70891077,51695124429400000⟩,⟨0,5215000,122,2661217115,24391267231848450⟩,⟨0,5215000,118,380576747,24391267231848450⟩,⟨0,5215000,126,606145532,24391267231848450⟩,⟨4,4715000,142,862641022,22304692494000000⟩,⟨4,4715000,5,231250195,22304692494000000⟩,⟨4,4765000,5,31217758,23468981262801690⟩,⟨0,5215000,4,165888598,24391267231848450⟩,⟨2,5665000,0,222305003,51695124429400000⟩,⟨0,5215000,130,236556347,24391267231848450⟩,⟨0,5215000,134,476515841,24391267231848450⟩]⟩
def lots10 : Scheme := ⟨439072439,[⟨1,4515000,0,2906522535,15272190060558790⟩,⟨0,5065000,6,810764226,21583467267078485⟩,⟨0,5215000,140,1207979737,22428772994328485⟩,⟨0,5215000,134,1904950404,22428772994328485⟩,⟨0,5215000,120,1346842513,22428772994328485⟩,⟨0,5215000,126,949305036,22428772994328485⟩,⟨2,5715000,0,218154947,52721831111554098⟩,⟨3,5715000,0,69240796,52721831111554098⟩,⟨4,4715000,118,860067933,21457671417000000⟩]⟩
def lots11 : Scheme := ⟨434684289,[⟨1,4515000,0,3107807094,15198710033519138⟩,⟨0,5065000,6,872629519,21583467267078485⟩,⟨0,5215000,140,1196496257,22428772994328485⟩,⟨0,5215000,134,1596778195,22428772994328485⟩,⟨0,5215000,120,2099915916,22428772994328485⟩,⟨0,5215000,126,102742599,22428772994328485⟩,⟨2,5715000,0,218069435,52517733543868320⟩,⟨3,5715000,0,69436702,52517733543868320⟩,⟨4,4715000,118,914195927,21457671417000000⟩]⟩
def lots12 : Scheme := ⟨433617616,[⟨1,4515000,0,3174860114,15120081810912631⟩,⟨0,5215000,140,1559300296,22428772994328485⟩,⟨0,5215000,134,1181839813,22428772994328485⟩,⟨0,5215000,120,647791172,22428772994328485⟩,⟨0,5215000,126,507648489,22428772994328485⟩,⟨0,5215000,124,1746233042,22428772994328485⟩,⟨4,4715000,126,49226259,21457671417000000⟩,⟨2,5715000,0,218046555,52295356327756347⟩,⟨3,5715000,0,69484997,52295356327756347⟩,⟨4,4715000,118,985174599,21457671417000000⟩]⟩
def lots13 : Scheme := ⟨431673571,[⟨1,4515000,0,3260634860,15114689238700000⟩,⟨0,5215000,140,1523181403,22428772994328485⟩,⟨0,5215000,134,1217056587,22428772994328485⟩,⟨0,5215000,120,480846470,22428772994328485⟩,⟨0,5215000,124,2724059033,22428772994328485⟩,⟨2,5715000,0,218006367,52041103030683819⟩,⟨3,5715000,0,69574935,52041103030683819⟩,⟨4,4715000,118,596771255,21457671417000000⟩]⟩
def lots14 : Scheme := ⟨427054203,[⟨1,4515000,0,3353553577,15114689238700000⟩,⟨0,5215000,140,1376788674,22428772994328485⟩,⟨0,5215000,134,1194891108,22428772994328485⟩,⟨0,5215000,120,1553070896,22428772994328485⟩,⟨0,5215000,126,1826198943,22428772994328485⟩,⟨4,4715000,126,191264999,21457671417000000⟩,⟨2,5715000,0,217911535,51826279385790936⟩,⟨3,5715000,0,69793292,51826279385790936⟩,⟨4,4715000,118,254281289,21457671417000000⟩]⟩
def lots15 : Scheme := ⟨424121555,[⟨1,4515000,0,3336461081,15114689238700000⟩,⟨0,5215000,140,1098409561,22428772994328485⟩,⟨0,5215000,134,1389648165,22428772994328485⟩,⟨0,5215000,120,2346870380,22428772994328485⟩,⟨0,5215000,126,723570922,22428772994328485⟩,⟨0,5215000,124,506673162,22428772994328485⟩,⟨2,5715000,0,217848280,51583356445547043⟩,⟨3,5715000,0,69936242,51583356445547043⟩,⟨4,4715000,118,340689008,21457671417000000⟩]⟩
def lots16 : Scheme := ⟨430807449,[⟨1,4515000,0,3327478620,15114689238700000⟩,⟨0,5215000,140,1478988709,21937507140170286⟩,⟨0,5215000,134,1134854475,21937507140170286⟩,⟨0,5215000,120,104347576,21937507140170286⟩,⟨0,5215000,126,2437509184,21937507140170286⟩,⟨0,5215000,124,644296517,21937507140170286⟩,⟨4,4715000,126,186793969,21171791061000000⟩,⟨2,5715000,0,218010898,51480936991000000⟩,⟨3,5715000,0,69563539,51480936991000000⟩,⟨4,4715000,118,149590916,21171791061000000⟩]⟩
def lots17 : Scheme := ⟨427366695,[⟨0,5265000,130,1141538375,22497554630598455⟩,⟨0,5265000,138,200493807,22497554630598455⟩,⟨0,5265000,142,1009493837,22497554630598455⟩,⟨4,4665000,4,75439712,20936548938100000⟩,⟨4,4765000,4,37685161,21510224594385973⟩,⟨1,4515000,0,3167923083,15114657010200000⟩,⟨3,5765000,0,68708108,52215104390635241⟩,⟨0,5265000,4,820427598,22497554630598455⟩,⟨0,5265000,136,594373994,22497554630598455⟩,⟨0,5115000,134,294952599,21360204168770286⟩,⟨0,5265000,124,1326185135,22497554630598455⟩,⟨2,5765000,0,215828768,52215104390635241⟩,⟨0,5265000,126,7715928,22497554630598455⟩,⟨0,5215000,6,24149308,21937507140170286⟩,⟨4,4765000,3,413211630,21510224594385973⟩,⟨0,5215000,8,407402500,21937507140170286⟩]⟩
def lots18 : Scheme := ⟨421658289,[⟨1,4565000,0,547485399,16183801905822133⟩,⟨0,5265000,130,72795733,22226158625870286⟩,⟨0,5265000,138,256166460,22226158625870286⟩,⟨0,5265000,142,558928509,22226158625870286⟩,⟨4,4765000,4,338801359,21407033183900000⟩,⟨1,4515000,0,2602103043,15112363304200000⟩,⟨3,5765000,0,68973402,51897148264502033⟩,⟨0,5265000,4,173032773,22226158625870286⟩,⟨0,5265000,134,518429777,22226158625870286⟩,⟨0,5265000,136,746617259,22226158625870286⟩,⟨0,5115000,134,242095075,21360204168770286⟩,⟨4,4765000,138,80617703,21407033183900000⟩,⟨0,5265000,124,244550832,22226158625870286⟩,⟨2,5765000,0,215712200,51897148264502033⟩,⟨0,5265000,126,1966498698,22226158625870286⟩,⟨0,5215000,6,271110059,21937507140170286⟩,⟨4,4765000,3,101390291,21407033183900000⟩,⟨0,5215000,8,754992214,21937507140170286⟩]⟩
def lots19 : Scheme := ⟨418817275,[⟨1,4565000,0,1397468970,16090523130551672⟩,⟨0,5265000,130,875890658,22226158625870286⟩,⟨0,5265000,138,509450570,22226158625870286⟩,⟨0,5265000,142,660867643,22226158625870286⟩,⟨4,4765000,4,83493432,21407033183900000⟩,⟨1,4515000,0,1756052155,15104321814000000⟩,⟨3,5765000,0,69109922,51560746184703667⟩,⟨0,5265000,4,961463422,22226158625870286⟩,⟨0,5265000,134,857331722,22226158625870286⟩,⟨2,5765000,0,215651753,51560746184703667⟩,⟨0,5265000,126,1175230680,22226158625870286⟩,⟨4,4765000,3,517536941,21407033183900000⟩,⟨0,5215000,8,619494120,21937507140170286⟩]⟩
def lots20 : Scheme := ⟨412755844,[⟨1,4565000,0,2953291365,15926929439549506⟩,⟨3,5765000,0,69411896,51159344377862974⟩,⟨4,4765000,4,232050986,21303028565000000⟩,⟨0,5265000,122,3554545821,22057287282793746⟩,⟨4,4765000,1,327744785,21303028565000000⟩,⟨0,5265000,138,365452742,22057287282793746⟩,⟨0,5265000,2,1426250432,22057287282793746⟩,⟨4,4765000,138,289657835,21303028565000000⟩,⟨1,4515000,0,184039853,15089062094400000⟩,⟨2,5915000,0,209072343,54683633603141039⟩]⟩
def lots21 : Scheme := ⟨414812912,[⟨1,4565000,0,3288157261,15815771956662976⟩,⟨0,5265000,130,961611304,21373420817088027⟩,⟨0,5265000,0,1226033856,21373420817088027⟩,⟨2,5765000,0,215567524,50671978477666494⟩,⟨4,4765000,146,462879456,21000139365061150⟩,⟨4,4715000,138,311639567,20763117422561150⟩,⟨0,4965000,2,272617156,19639333473742206⟩,⟨0,4765000,2,505439102,18524117352411080⟩,⟨0,5265000,145,23401342,21373420817088027⟩,⟨0,5215000,140,620954093,21082229718438027⟩,⟨3,5765000,0,69287128,50671978477666494⟩]⟩
def lots22 : Scheme := ⟨414326177,[⟨1,4565000,0,3196845454,15687800180435258⟩,⟨0,5265000,130,1017828002,21373420817088027⟩,⟨0,5265000,0,1248587093,21373420817088027⟩,⟨2,5765000,0,215552592,50166216805760651⟩,⟨4,4765000,146,362073728,21000139365061150⟩,⟨4,4715000,138,371322181,20763117422561150⟩,⟨0,4965000,2,346665043,19639333473742206⟩,⟨0,4665000,2,371915492,17976068663611905⟩,⟨0,5215000,140,713590395,21082229718438027⟩,⟨3,5765000,0,69311563,50166216805760651⟩]⟩
def lots23 : Scheme := ⟨420919937,[⟨1,4565000,0,2878279249,15551489905260141⟩,⟨4,4765000,2,142364616,21000139365061150⟩,⟨4,4765000,146,473008282,21000139365061150⟩,⟨4,4765000,140,332414617,21000139365061150⟩,⟨3,5815000,0,67992927,50808997269871929⟩,⟨2,5815000,0,213620765,50808997269871929⟩,⟨0,5315000,140,540868021,21664611915738027⟩,⟨0,5315000,144,65898502,21664611915738027⟩,⟨0,5315000,132,1640823496,21664611915738027⟩,⟨0,5315000,0,804413896,21664611915738027⟩,⟨0,5315000,118,1195387298,21664611915738027⟩,⟨0,5315000,149,20767682,21664611915738027⟩]⟩
def lots24 : Scheme := ⟨419026886,[⟨1,4565000,0,2939941685,15506667971139471⟩,⟨4,4765000,2,158301623,21000139365061150⟩,⟨4,4765000,146,295241178,21000139365061150⟩,⟨4,4765000,140,345136859,21000139365061150⟩,⟨3,5815000,0,68079343,50571691114288590⟩,⟨2,5815000,0,213582229,50571691114288590⟩,⟨0,5315000,140,645639740,21664611915738027⟩,⟨0,5315000,132,1858350926,21664611915738027⟩,⟨4,4765000,122,77241171,21000139365061150⟩,⟨0,5315000,0,779096833,21664611915738027⟩,⟨0,5315000,118,461490394,21664611915738027⟩,⟨0,5315000,128,501600903,21664611915738027⟩]⟩
def lots25 : Scheme := ⟨412698288,[⟨3,5865000,0,67399268,51308837257100000⟩,⟨0,5315000,0,1022268139,20900119001663412⟩,⟨0,5315000,144,221617712,20900119001663412⟩,⟨0,5265000,149,195860351,20614598172263412⟩,⟨0,5315000,130,1942226102,20900119001663412⟩,⟨0,5315000,132,63924936,20900119001663412⟩,⟨4,4815000,138,184770772,21602200015153993⟩,⟨4,4815000,136,332410003,21602200015153993⟩,⟨2,5915000,0,209318780,52369201961090091⟩,⟨4,4815000,144,136530355,21602200015153993⟩,⟨1,4565000,0,3155928693,15448113284116002⟩,⟨0,5315000,140,588370474,20900119001663412⟩]⟩
def lots26 : Scheme := ⟨401863580,[⟨3,5865000,0,67856778,51097218744500000⟩,⟨0,5315000,0,1409572213,20900119001663412⟩,⟨4,4765000,138,346211043,20579078857908690⟩,⟨4,4765000,145,89423551,20579078857908690⟩,⟨0,5015000,2,800131927,19199374084606287⟩,⟨0,5315000,2,889903713,20900119001663412⟩,⟨0,5315000,144,403992378,20900119001663412⟩,⟨4,4765000,0,4457667,20579078857908690⟩,⟨0,5265000,6,71025486,20614598172263412⟩,⟨2,6165000,0,199191383,57835122247357650⟩,⟨1,4615000,0,3058686400,16646114395644257⟩,⟨4,4765000,146,289998834,20579078857908690⟩]⟩
def lots27 : Scheme := ⟨403309821,[⟨3,5865000,0,67784710,50995342910850000⟩,⟨0,5315000,0,1235926136,20900119001663412⟩,⟨4,4765000,138,297460871,20579078857908690⟩,⟨4,4765000,145,272300046,20579078857908690⟩,⟨0,5015000,2,710979460,19199374084606287⟩,⟨0,5315000,2,955938003,20900119001663412⟩,⟨0,5315000,144,496987561,20900119001663412⟩,⟨4,4765000,0,74230144,20579078857908690⟩,⟨0,5265000,6,321574192,20614598172263412⟩,⟨2,6165000,0,199219106,57521417674302036⟩,⟨1,4615000,0,3008529299,16576344002142027⟩,⟨4,4765000,146,81502394,20579078857908690⟩]⟩
def lots28 : Scheme := ⟨424182350,[⟨3,5865000,0,66894417,50448398259666732⟩,⟨0,5315000,0,607381203,20900119001663412⟩,⟨0,5265000,6,200682601,20614598172263412⟩,⟨0,5365000,2,130514764,21892465946187801⟩,⟨0,5315000,130,2313692565,20900119001663412⟩,⟨0,5315000,128,41867044,20900119001663412⟩,⟨0,5315000,132,172074462,20900119001663412⟩,⟨0,4915000,2,190295716,18637988713306287⟩,⟨4,4815000,138,330333369,20811348423408690⟩,⟨4,4815000,136,325233017,20811348423408690⟩,⟨2,5915000,0,209527885,51468089701228284⟩,⟨4,4815000,144,452616757,20811348423408690⟩,⟨1,4565000,0,2744805510,15244556686664534⟩,⟨0,5315000,140,199728299,20900119001663412⟩,⟨0,5315000,142,234783771,20900119001663412⟩]⟩
def lots29 : Scheme := ⟨422965967,[⟨3,5865000,0,66946125,50139360292704735⟩,⟨0,5315000,0,785294284,20900119001663412⟩,⟨0,5265000,6,51539070,20614598172263412⟩,⟨0,5365000,2,653949178,21185639831063412⟩,⟨0,5315000,130,79665966,20900119001663412⟩,⟨0,5315000,128,603565832,20900119001663412⟩,⟨0,5315000,132,601229047,20900119001663412⟩,⟨0,4915000,2,309452228,18637988713306287⟩,⟨4,4815000,138,237259031,20811348423408690⟩,⟨4,4815000,136,511537670,20811348423408690⟩,⟨2,5915000,0,209503364,51135056312480140⟩,⟨4,4815000,144,295049190,20811348423408690⟩,⟨1,4565000,0,2812648963,15176387329596013⟩,⟨0,5315000,140,629284554,20900119001663412⟩,⟨0,5315000,142,84579189,20900119001663412⟩]⟩
def lots30 : Scheme := ⟨429927927,[⟨1,4515000,0,3033916453,14802955896900000⟩,⟨0,5115000,2,289277557,19042804492425153⟩,⟨0,5215000,140,391909385,19623377977125153⟩,⟨0,5215000,134,913680232,19623377977125153⟩,⟨0,5215000,126,2354403580,19623377977125153⟩,⟨2,5715000,0,217961257,46766669262500000⟩,⟨3,5715000,0,69584128,46766669262500000⟩,⟨4,4715000,118,21034220,19801049769863218⟩,⟨4,4815000,136,844378491,20272503448063218⟩,⟨4,4665000,1,8937862,19565322930763218⟩,⟨4,4815000,149,555479,20272503448063218⟩,⟨0,5365000,144,31095595,20494238204175153⟩,⟨0,5365000,142,267102010,20494238204175153⟩]⟩
def lots31 : Scheme := ⟨423007730,[⟨0,5215000,140,202001247,19623377977125153⟩,⟨0,5215000,134,639503748,19623377977125153⟩,⟨0,5215000,126,3138355274,19623377977125153⟩,⟨4,4715000,118,50026820,19801049769863218⟩,⟨4,4815000,136,665452424,20272503448063218⟩,⟨0,5365000,144,102894761,20494238204175153⟩,⟨0,5365000,142,173443255,20494238204175153⟩,⟨2,5815000,0,213634293,47491046892800000⟩,⟨4,4815000,134,187738207,20272503448063218⟩,⟨3,5815000,0,67898800,47491046892800000⟩,⟨1,4565000,0,2955167692,14856886474350000⟩]⟩
def lots32 : Scheme := ⟨404263484,[⟨2,6215000,0,197536730,52968951245762643⟩,⟨3,5965000,0,65908501,48426153166500021⟩,⟨4,4865000,2,208863755,20508230287163218⟩,⟨0,5465000,142,57204381,21074811688875153⟩,⟨1,4615000,0,3097387845,15546775646181016⟩,⟨0,5465000,126,341657356,21074811688875153⟩,⟨4,4865000,138,297453348,20508230287163218⟩,⟨0,5465000,128,3022482251,21074811688875153⟩,⟨0,5465000,140,67935837,21074811688875153⟩,⟨0,5465000,138,672155171,21074811688875153⟩,⟨0,5215000,1,38484128,19623377977125153⟩,⟨0,5465000,145,29707592,21074811688875153⟩,⟨0,5465000,144,60139336,21074811688875153⟩,⟨0,5465000,146,21312002,21074811688875153⟩,⟨4,4865000,136,138244445,20508230287163218⟩,⟨4,4865000,134,149482189,20508230287163218⟩]⟩
def lots33 : Scheme := ⟨415127626,[⟨2,6215000,0,197714350,50795739061533568⟩,⟨3,5965000,0,65445111,47291608084750000⟩,⟨4,4865000,2,1030665904,17550372569891791⟩,⟨1,4615000,0,2547164382,15104122049951961⟩,⟨0,5465000,126,1571733562,17767474252591267⟩,⟨4,4865000,138,408451038,17550372569891791⟩,⟨0,5465000,138,2446676512,17767474252591267⟩]⟩
def lots34 : Scheme := ⟨399504294,[⟨2,6215000,0,299655018,50536142248817313⟩,⟨3,5965000,0,66124392,48344009396000000⟩,⟨4,4865000,2,624444641,17550372569891791⟩,⟨1,4615000,0,2649593173,14667550701680777⟩,⟨0,5465000,126,2964851819,16720222718786600⟩,⟨4,4865000,138,723303059,17550372569891791⟩,⟨0,5465000,138,920481782,16720222718786600⟩]⟩
def lots35 : Scheme := ⟨384143065,[⟨2,6215000,0,436219487,50928377142000000⟩,⟨3,5965000,0,66892218,48806361427750000⟩,⟨4,4865000,2,659526311,17550372569891791⟩,⟨0,5465000,142,1590215674,16609762232061207⟩,⟨1,4615000,0,2497706216,14104725360000000⟩,⟨0,5465000,126,1911660604,16609762232061207⟩,⟨4,4865000,138,543275047,17550372569891791⟩,⟨0,5465000,138,466397942,16609762232061207⟩]⟩
def lots36 : Scheme := ⟨387336656,[⟨1,4615000,0,830740657,13689843560800000⟩,⟨2,6315000,0,194234405,51360539486283350⟩,⟨4,5065000,138,324813492,21167012987858211⟩,⟨4,5065000,136,258617268,21167012987858211⟩,⟨4,5065000,13,18359606,21167012987858211⟩,⟨4,5015000,16,6281691,20934408398408211⟩,⟨4,5065000,16,48248692,21167012987858211⟩,⟨3,6315000,0,60801707,51360539486283350⟩,⟨0,5865000,142,356088907,21100530092400000⟩,⟨0,5865000,144,681468910,21100530092400000⟩,⟨0,5865000,134,1915983663,21100530092400000⟩,⟨0,5865000,126,1342020626,21100530092400000⟩,⟨1,4715000,0,2312880704,15501943605972866⟩]⟩
def lots37 : Scheme := ⟨385543530,[⟨1,4615000,0,128363765,13456863252800000⟩,⟨2,6315000,0,206179073,50965239184074648⟩,⟨4,5065000,138,641429627,20658327180822560⟩,⟨4,5065000,136,313220366,20658327180822560⟩,⟨3,6315000,0,60898723,50965239184074648⟩,⟨0,5865000,142,1493519213,20376007709900000⟩,⟨0,5865000,134,257583540,20376007709900000⟩,⟨0,5865000,126,2185312391,20376007709900000⟩,⟨1,4715000,0,3035740929,15114784295420160⟩]⟩
def lots38 : Scheme := ⟨381785462,[⟨2,6315000,0,310605659,50571108458923668⟩,⟨4,5065000,136,882996045,19897934187348870⟩,⟨3,6315000,0,61041786,50571108458923668⟩,⟨0,5865000,142,1199553243,19399190521200000⟩,⟨0,5865000,126,3033454240,19399190521200000⟩,⟨1,4715000,0,2682052630,14599577053722171⟩]⟩
def lots39 : Scheme := ⟨372401532,[⟨2,6315000,0,434042127,49667736159166300⟩,⟨4,5065000,136,1590165796,17626193810338005⟩,⟨3,6315000,0,61418836,49667736159166300⟩,⟨0,5865000,142,352004194,17220230205750000⟩,⟨0,5865000,126,3001842044,17220230205750000⟩,⟨1,4715000,0,2758858149,13473354345610941⟩]⟩


















structure Program where
  sheet : Sheet
  flags : Nat → Nat
  screened : Bool

namespace Program
def vacant (m : Program) (p : Part) (k : Nat) : Bool :=
  m.sheet.vacant p k ||
  (decide (3 < k ∧ k < 9) &&
    let w := m.sheet.window p
    let a := m.sheet.book p.tag
    let c := m.flags p.tag
    (decide (w.time < c / 16) ||
     (c.testBit 3 && m.screened && decide (w.time ≤ 900001)) ||
     (c.testBit 1 && decide (w.J < a.J)) ||
     (c.testBit 2 && decide (w.J < a.H))))

def price (m : Program) (p : Part) (k v y : Nat) : Price :=
  let a := m.sheet.ticket p k v y
  if 9 ≤ k ∧ k ≤ 11 then
    let law := m.sheet.law
    let n := lowDegreeN (m.sheet.top p k)
    let u := «over» (law.tax.lowAt k*reciprocalN (law.tax.L₀*n)) n
    let fee := if k=9 then 417619641 else 265*unit
    let sz := max (portion unit fee) (portion a.q (law.hi*500000))
    let b := max a.direct (u+times (p.lo/2) sz)
    {a with direct := b, h := if k=9 then 0 else b, fee := fee}
  else a

def extend (x : Quote) (z zPeak19 : Nat) : Quote :=
  {x with rate := fun i => if i=4 then z else x.rate i,
          one := fun i => if i=4 then zPeak19 else x.one i}

def ordinaryPrice (k : Nat) (a : Price) :=
  if k = 10 then {a with g := 0, jet := 0} else a

def bid (m : Program) (p : Part) (k v y : Nat) : Quote :=
  let a := m.price p k v y
  let upper := m.sheet.law.hi
  let b := a.quote upper
  if 3 < k ∧ k < 9 then
    let t := m.sheet.book p.tag
    extend b (max t.g («over» (times t.G a.q) (upper*500000))) t.G
  else if k=10 ∨ 12 ≤ k then extend ((ordinaryPrice k a).quote upper) a.g p.lo
  else extend b 0 0

def leaf (m : Program) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.sheet.legal p k v y &&
    decide (10000000000000000 ≤ score (m.bid p k v y) m.sheet.rate))
def run (m : Program) (s : Script) : Nat → Part → Nat → Bool
  | 0, _, _ => false
  | n+1,p,i =>
    let c := s.op i
    let t := c%4
    if t=0 then m.leaf p s.kind (c/4) (s.root i)
    else
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.sheet.book p.tag).l ≠ 0) &&
        m.run s n (m.sheet.child p s.kind t false) (i+1)) &&
        m.run s n (m.sheet.child p s.kind t true) (i+c/4)
def fits (m : Program) (s : Script) := m.run s 30 (m.sheet.beginAt s) 0
def free (m : Program) (stop : Nat) :=
  let p : Price := ⟨stop,m.sheet.law.pay (stop-215000) 0,0,0,0,0,0,0,265*unit,0,0⟩
  extend (p.quote m.sheet.law.hi) 0 0
end Program
inductive Checked (m : Program) : List Script → Prop where
  | nil : Checked m []
  | step {s : Script} {l : List Script} (fit : m.fits s = true) (tail : Checked m l) :
      Checked m (s::l)
structure Concert where
  core : Program
  stop : Nat
  scripts : List Script
structure Certified (c : Concert) : Prop where
  free : 10000000000000000 ≤ score (c.core.free c.stop) c.core.sheet.rate
  rows : Checked c.core c.scripts

def pick (b v w d i : Nat) : Nat := entry w d (entry b v i)
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def credit(α b y:ℚ):ℚ:=
 if (100-α)*b<100*y then b else if α*b<100*y then y else 0
theorem credit_sum{ι:Type*}{I:Finset ι}{f:ι→ℚ}{α b:ℚ}
  (hb:0≤b)(ha:α≤50)
  (h:∀i∈I,0≤f i)(cap: ∑i∈I,f i≤b):
  ∑i∈I,credit α b (f i)≤b:=by
 classical
 by_cases large:∃i∈I,(100-α)*b<100*f i
 · obtain⟨i,hi,hi'⟩:=large
   rw[sum_eq_single_of_mem i hi]
   · rw[credit,if_pos hi']
   intro j hj hj'
   have sub:({j,i}:Finset ι)⊆I:=by
    intro a ha
    simp only[mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hj
    exact hi
   have both:=(sum_le_sum_of_subset_of_nonneg sub (fun a ha _=>h a ha)).trans cap
   rw[sum_pair hj'] at both
   have small:100*f j≤α*b:=by linarith only[both,hi']
   have lo:α*b≤(100-α)*b:=mul_le_mul_of_nonneg_right (by linarith only[ha]) hb
   rw[credit,if_neg (not_lt.mpr (small.trans lo)),if_neg (not_lt.mpr small)]
 push Not at large
 apply le_trans _ cap
 apply sum_le_sum
 intro i hi
 rw[credit,if_neg (not_lt.mpr (large i hi))]
 split
 · exact le_rfl
 exact h i hi
theorem credit_mono{α b y z:ℚ}(ha:0≤α)(hb:0≤b)(he:y≤z):
  credit α b y≤credit α b z:=by
 have pos:=mul_nonneg ha hb
 unfold credit
 split_ifs<;>linarith
theorem credit_pct{t b y:ℕ}(ht:t≤100):
  budget (pct t b y)=credit t (budget b) (budget y):=by
 have hi:(100-t)*b<100*y↔(100-(t:ℚ))*budget b<100*budget y:=by
  rw[←Nat.cast_lt (α:=ℚ)]
  unfold budget
  push_cast [Nat.cast_sub ht]
  constructor<;>intro h<;>linarith
 have lo:t*b<100*y↔(t:ℚ)*budget b<100*budget y:=by
  rw[←Nat.cast_lt (α:=ℚ)]
  unfold budget
  push_cast
  constructor<;>intro h<;>linarith
 unfold pct credit
 simp only[←hi,←lo]
 split_ifs<;>simp[budget]
def collect(a:Lot)(r:Entry):=
 if a.steps<100 then a.collect r else
  value a.weight*credit (↑(a.steps-100:ℕ)) (budget a.denom) (a.pay r)/budget a.denom
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}
theorem total(h:a.Full I r)(hd:0<a.denom)(ht:a.steps≤150):
  ∑i∈I,collect a (r i)≤budget a.price:=by
 by_cases hs:a.steps<100
 · simpa only[collect,if_pos hs] using Lot.total h hd
 have hp:0<budget a.denom:=by unfold budget;positivity
 have hh:(↑(a.steps-100:ℕ):ℚ)≤50:=by exact_mod_cast (show a.steps-100≤50 by omega)
 have hu:=credit_sum hp.le hh h.1 h.2
 simp only[collect,if_neg hs,←sum_div,←mul_sum]
 apply(div_le_iff₀ hp).mpr
 apply(mul_le_mul_of_nonneg_left hu (Dual.val_nn a.weight)).trans
 rw[Lot.price,if_neg (show a.steps≠0 by omega)]
 change value a.weight*_≤_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
variable{x:Quote}{e:Entry}
theorem lower(u:x.Applies e)(hd:0<a.denom)(ht:a.steps≤150):
  budget (earned x a)*e.N≤collect a e:=by
 by_cases hs:a.steps<100
 · simpa only[earned,collect,if_pos hs] using Quote.lower u hd
 have hp:0<budget a.denom:=by unfold budget;positivity
 have hh:budget (x.one a.slot*(a.stop-x.time))≤a.pay e:=by
  have hx:value (x.one a.slot)*value (a.stop-x.time)≤a.pay e:=
   mul_le_mul (u.base _) (Quote.time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
  rw[←show value (x.one a.slot)*value (a.stop-x.time)=budget (x.one a.slot*(a.stop-x.time)) by
   unfold budget value rat;push_cast;ring]
  exact hx
 let n:=pct (a.steps-100) a.denom (x.one a.slot*(a.stop-x.time))
 have hm:budget n≤credit (↑(a.steps-100:ℕ)) (budget a.denom) (a.pay e):=by
  unfold n
  rw[credit_pct (by omega)]
  exact credit_mono (Nat.cast_nonneg _) hp.le hh
 rw[earned,if_neg hs,collect,if_neg hs]
 apply(le_div_iff₀ hp).mpr
 have hu:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.div_mul_le_self (x.size*a.weight*n) a.denom)
 have hl:budget (x.size*a.weight*n/a.denom)*e.N*budget a.denom ≤
   (value x.size*e.N)*(value a.weight*budget n):=by
  have hy:=mul_le_mul_of_nonneg_right hu u.nonneg
  unfold value rat budget
  push_cast at hy ⊢
  linarith only[hy]
 apply hl.trans
 apply le_trans (mul_le_mul_of_nonneg_right u.count
  (mul_nonneg (Dual.val_nn _) (by unfold budget;positivity)))
 rw[one_mul]
 exact mul_le_mul_of_nonneg_left hm (Dual.val_nn _)
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def row(r:Entry)(z:ℚ)(j:ℕ):Entry:=
 {r with J:=if j=4 then z else r.J}
def atSlot (x : Quote) (j : ℕ) : Quote :=
  {x with rate := fun k => if k = j then x.rate k else 0,
          one := fun k => if k = j then x.one k else 0}
def Applies(x:Quote)(r:Entry)(z:ℚ):Prop:=
 ∀j,(atSlot x j).Applies (row r z j)
def legal(s:Scheme)(upper limit:ℕ):Bool:=
 s.valid upper limit && s.lots.all (fun a=>decide (a.steps≤150))
def charge(s:Scheme)(r:Entry)(z:ℚ):=
 value s.main*r.Q+(s.lots.map (fun a=>collect a (row r z a.slot))).sum
variable{x:Quote}{e:Entry}{y:ℚ}{s:Scheme}{l:List Lot}
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{z:ι→ℚ}
theorem earn_all(u:Applies x e y)(h:∀a∈l,0<a.denom∧a.steps≤150):
  budget (l.map (earned x)).sum*e.N ≤
   (l.map (fun a=>collect a (row e y a.slot))).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  rw[show budget (earned x a+(l.map (earned x)).sum) =
   budget (earned x a)+budget (l.map (earned x)).sum by unfold budget;push_cast;ring,add_mul]
  have ha:=h a (by simp)
  have eq:earned (atSlot x a.slot) a=earned x a:=by
   simp[earned,Quote.earned,Quote.steps,atSlot]
  have hh:=lower (u a.slot) ha.1 ha.2
  rw[eq] at hh
  exact add_le_add hh (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
theorem collect_all(h:∀a∈l,a.Full I (fun v=>row (r v) (z v) a.slot))
  (ok:∀a∈l,0<a.denom∧a.steps≤150):
  ∑i∈I,(l.map (fun a=>collect a (row (r i) (z i) a.slot))).sum ≤
   budget (l.map Lot.price).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (a.price+(l.map Lot.price).sum) =
   budget a.price+budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
  have ha:=ok a (by simp)
  exact add_le_add (total (h a (by simp)) ha.1 ha.2)
   (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)) (fun j hj=>ok j (List.mem_cons_of_mem _ hj)))
theorem cover(u:Applies x e y)(h:∀a∈s.lots,0<a.denom∧a.steps≤150)
  (hc:10000000000000000≤ score x s):e.N≤charge s e y:=by
 have hb:1≤budget (score x s):=by
  unfold budget
  exact(one_le_div (by norm_num:(0:ℚ)<10000000000000000)).mpr (by exact_mod_cast hc)
 have hp:budget (score x s)=value s.main*value x.q+budget (s.lots.map (earned x)).sum:=by
  unfold score budget value rat;push_cast;ring
 rw[hp] at hb
 apply le_trans (le_mul_of_one_le_left (u 0).nonneg hb)
 change (value s.main*value x.q+_)*e.N≤_
 rw[add_mul,mul_assoc]
 exact add_le_add (mul_le_mul_of_nonneg_left (u 0).child (Dual.val_nn _)) (earn_all u h)
theorem settle{upper limit:ℕ}(hs:legal s upper limit=true)
  (hgrid:∀a∈s.lots,a.Full I (fun v=>row (r v) (z v) a.slot))
  (hrow:∀a∈I, ∃x:Quote,Applies x (r a) (z a)∧10000000000000000≤ score x s)
  (hq:(∑i∈I,(r i).Q)≤rat 200 upper):
  ∑i∈I,(r i).N≤budget limit:=by
 simp only[legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 have ok:∀a∈s.lots,0<a.denom∧a.steps≤150:=
  fun a ha=>⟨hs.1.2 a ha,hs.2 a ha⟩
 have hc:∀i∈I,(r i).N≤charge s (r i) (z i):=by
  intro i hi
  obtain⟨x,u,h⟩:=hrow i hi
  exact cover u ok h
 rw[←hs.1.1,Scheme.price]
 apply le_trans (sum_le_sum hc)
 unfold charge
 rw[sum_add_distrib,←mul_sum]
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
  (collect_all hgrid ok)) ?_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.Auction.Peak
end
