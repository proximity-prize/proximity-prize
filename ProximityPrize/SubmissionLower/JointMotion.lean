import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.Sky005
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section
open Finset
namespace Iris71
namespace Motion
variable{ι κ:Type*}
def FixedLayer(κ:Type*)(P:Motion)(I:Finset ι)(weight t N:ι→ℚ)(R v r₁ r₂:ℚ):Prop:=
 Profile P.dim R r₁ r₂ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.Factor I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤1-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
variable{P:Motion}{I:Finset ι}{weight t N:ι→ℚ}{W a T:ℚ}
theorem FixedLayer.layer{R v r₁ r₂:ℚ}(h:FixedLayer κ P I weight t N R v r₁ r₂):
  Layer κ P I weight t N R v:=⟨r₁,r₂,h⟩
theorem FixedLayer.moving{R v r₁ r₂:ℚ}(F:FixedLayer κ P I weight t N R v r₁ r₂)
  (H:MotionRate P W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(1-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let loss:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(1-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=sum_order H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+loss i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,mean_mul hM]
  exact add_le_add_right hStatic _
 have hJ:=two_cut_jensen (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,loss] at hJ
 have hcost:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
 apply le_of_mul_le_mul_left _ hM
 unfold z at hcost
 rw[←sub_sub] at hcost
 apply(hcost.trans hT').trans_eq
 ring
end Motion
end Iris71
end
section
set_option maxHeartbeats 1250000

section
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:Motion}
variable{w N t:ι→ℚ}{x y v R:ℚ}
theorem FixedLayer.inclusion{r₁ r₂:ℚ}(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.FixedLayer κ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v r₁ r₂):
  P.FixedLayer κ I w t N R v r₁ r₂:=by
 obtain⟨hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,S,m,y,fun j=>liftZero J (a j),
  fun j hj=>⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[sum_lift h hw]
 simp only[liftZero_eq]
 exact hs
end Iris71.Motion
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi

section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
end

section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
end
end Atlas71.Multi
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor

section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
structure FixedSource(l₀:Lens τ ι ν) (N:Net Ω (Fin 5)) (C:ℕ) (Q:Motion)
  {μ:ℚ}(rows:Layers μ){κ:Type}(U₀:Finset κ)(w t count:κ→ℚ):Prop where
 nonneg:∀i∈U₀,0≤w i
 time:∀i∈U₀,0≤t i
 price:∀i∈U₀,Q.f*w i≤count i
 layer:∀I⊆U₀,0<(∑i∈I,w i)→ ∀i<rows.n,0<rows.R i →
  ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T→(j:ℚ)/unitC C=rows.level i →
   LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
    Q.FixedLayer ℕ I w t count (rows.R i) (rows.level i) (ratio d 1) (ratio d 2)

theorem FixedSource.source{l₀:Lens τ ι ν}(h:l₀.FixedSource N C Q rows U₀ w t count)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows):
  Q.Source ℕ rows U₀ w t count:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,hd⟩:=hF.layer i hi hR
 exact(h.layer I hI hpos i hi hR j d hj he hd).layer
end Lens
end

section
namespace Pane
variable(p:Pane)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def FixedPressure(p:Pane)(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}
  (rows:Layers μ)(z s b Q:ℚ):Prop:=
 ∀i<rows.n,0<rows.R i→ ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T →
  (j:ℚ)/unitC C=rows.level i →
  ∀hd:LayerData fourSlots (rest p.o limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
   z<rows.level i→hd.four.pressureAt (rows.level i-z) s b Q

theorem FixedPressure.pressure{p:Pane}{Q:ℚ}(q:p.FixedPressure N C rows z s b Q)
  (hF:Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows):
  Pressure rows z s b Q:=by
 intro i hi hr ht
 obtain⟨j,d,hj,he,hd⟩:=hF.layer i hi hr
 exact⟨hd.four,q i hi hr j d hj he hd ht⟩
end Pane
end
end Iris71.Geo
end
end
end
end
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Motion
open Finset
/-- The residual pair comes from one layer. The mode records the lens
used for the motion estimate, and the first pane supplies the pressure. -/
inductive Alignment{R:ℚ} (P:Residual4 R):ℕ→Residual3 R→ Prop
 | base (U:Residual3 R) (h:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃):Alignment P 3 U
 | left:Alignment P 4 P.toResidual3
 | right (U:Residual4 R) (h:R≤ min 1 (1+4*P.r₁-4*U.r₁)*U.r₄):
   Alignment P 5 U.toResidual3

structure Linked(κ:Type*) (F:Motion) (mode:ℕ) {m:ℚ}
  (L:Layers m){ι:Type*}(I:Finset ι)(weight t N:ι→ℚ)(t₀ s b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤weight i
 time:∀i∈I,0≤t i
 price:∀i∈I,F.f*weight i≤N i
 layer:∀J⊆I,0<(∑i∈J,weight i)→ ∀i<L.n,0<L.R i →
  ∃(P:Residual4 (L.R i)) (U:Residual3 (L.R i)),
   (t₀<L.level i→ P.pressureAt (L.level i-t₀) s b Q) ∧
   P.r₁≤1-Certificate.shadowRate s*(L.level i-Certificate.shadowEdge s) ∧
   Alignment P mode U ∧
   F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable{ι κ:Type*}{F:Motion}{mode:ℕ}{m t₀ s b Q:ℚ}
variable{L:Layers m}{I:Finset ι}{weight t N:ι→ℚ}
theorem Linked.source(h:F.Linked κ mode L I weight t N t₀ s b Q):
  F.Source κ L I weight t N:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro J hJ hp i hi hR
 obtain⟨_,_,_,_,_,h⟩:=h.layer J hJ hp i hi hR
 exact h.layer

end Iris71.Motion
namespace Iris71.Dual
open Certificate Finset
structure LinkedSources(κ:Type*) {ι:Type*} (p:Parameters) (P:Phase) (D:Catalog)
  (I:Finset ι)(r:ι→Entry)(L:Layers (val p.mass))(Q:ℚ):Prop
  extends Sources κ p P D I r L Q where
 moveG:Motion.Linked κ p.G 3 L I (fun i=>(r i).sG) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 moveH:Motion.Linked κ p.H 4 L I (fun i=>(r i).sH) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 moveJ:Motion.Linked κ p.H 5 L I (fun i=>(r i).sJ) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 weakG:Motion.Linked κ p.g 3 L I (fun i=>(r i).g) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 weakH:Motion.Linked κ p.h 4 L I (fun i=>(r i).h) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
end Iris71.Dual
noncomputable section
namespace Iris71.Geo.Pane
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective


end Iris71.Geo.Pane
end
