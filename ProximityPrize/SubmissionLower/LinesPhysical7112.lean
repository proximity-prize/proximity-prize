import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.Sky005
import ProximityPrize.SubmissionLower.RibbonTables
import ProximityPrize.SubmissionLower.LegacyPart214
import ProximityPrize.SubmissionLower.North050
import ProximityPrize.SubmissionLower.RevisedNorth046
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
end
section
set_option autoImplicit false
section

end
section

end
section

end
section

end
section
-- Adapted from Sky002 and Sky034 with shared residual bounds in the row hypotheses.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Iris71.Certificate
open Finset
structure Bin.LinkedValid(b:Bin) (p:Parameters) (Q:ℚ) (ι κ:Type*):Prop where
 grid:b.table.Valid
 strongG:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Linked κ p.G 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  Prefix I w t 100000000 b.table.size b.table.right b.table.G
 strongH:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Linked κ p.H 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  Prefix I w t 100000000 b.table.size b.table.right b.table.H
 strongJ:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Linked κ p.H 5 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  Prefix I w t 100000000 b.table.size b.table.right b.table.H
 weakG:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Linked κ p.g 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
   (b.table.moments 0) (b.table.moments 1)
 weakH:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Linked κ p.h 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
   (b.table.moments 2) (b.table.moments 3)
 coarse:∀{I:Finset ι} {w t:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
   (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate

namespace Iris71.Dual
open Certificate Finset
universe u v
variable{κ:Type v}{ι:Type u}{p:Parameters}{P:Phase}{D:Catalog}{I:Finset ι}
variable{r:ι→Entry}{L:Layers (val p.mass)}{Q:ℚ}{b:Bin}{n:ℕ}

theorem LinkedSources.nonneg(h:LinkedSources κ p P D I r L Q):rat 200 0≤Q:=by
 rw[rat,Nat.cast_zero,zero_div]
 exact(sum_nonneg fun i hi=>(h.basic i hi).charge).trans h.total

theorem LinkedSources.sum_bound(h:LinkedSources κ p P D I r L Q)
  (hs:b.Selected L Q)(hv:b.LinkedValid p Q ι κ)(hd:Bound.{u} P p D b n):
  (∑i∈I,(r i).N)≤val n:=by
 have g:=hv.weakG hs.2 h.weakG (h.toSources.mass h.g.nonneg)
 have h':=hv.weakH hs.2 h.weakH (h.toSources.mass h.h.nonneg)
 have H:=hv.coarse hs.2 h.H (h.toSources.mass h.H.nonneg)
 have J:=hv.coarse hs.2 h.J (h.toSources.mass h.J.nonneg)
 apply hd.result hv.grid _ _ h.basic h.localBound
 · exact⟨hv.strongG hs.2 h.moveG,hv.strongH hs.2 h.moveH,hv.strongJ hs.2 h.moveJ,
    g.pref,h'.pref,H.pref,J.pref⟩
 · exact⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
    ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual

namespace Iris71.Certificate
universe u v
theorem Bin.Valid.link{p:Parameters}{b:Bin}{ι:Type u}{κ:Type v}{Q:ℚ}
  (h:Bin.Valid.{u,v,u,v,u,v,u,v,u} b p):b.LinkedValid p Q ι κ:=
 ⟨h.grid,fun x g=>h.strongG x g.source,
  fun x g=>h.strongH x g.source,fun x g=>h.strongH x g.source,
  fun x g=>h.weakG x g.source,fun x g=>h.weakH x g.source,h.coarse⟩
end Iris71.Certificate
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRecipe71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
section
def weakTop:ℚ:=95307986/24914673
def halfTop:ℚ:=88024/28896
def weakHalf:ℚ:=23087077759/7830325800
def smallFront:ℚ:=val 6000000
def smallBack:ℚ:=val 3030000
structure Recipe(p:Parameters) (E:ℚ):Prop where
 gap:0<val p.gap
 G:baseLens.Compatible p.G E
 H:∀l:Pane,l.lens.Compatible p.H E
 g:baseLens.Compatible p.g E
 h:firstPane.lens.Compatible p.h E
 sg:p.G.Y=topRate
 sh:p.H.Y=halfTop
 wg:p.g.Y=weakTop
 wh:p.h.Y=weakHalf
 fg:2*p.G.f≤ smallFront
 fg':2*p.g.f≤ smallFront
 fh:p.H.f≤ smallBack
 fh':p.h.f≤ smallBack
 L:p.G.L=11∧p.H.L=11∧p.g.L=11∧p.h.L=11
 A:p.H.A=p.G.A∧p.g.A=p.G.A∧p.h.A=p.G.A
open Iris71.Certificate.Data
end

/- AtlasTier71 -/
section
def Classified(family:Family)(P:Ideal R):Prop:=family= .base ∨
 ∃F d,PlaneLaw P F d∧match family with
 | .full=>topRate≤ intrinsic F
 | .weak=>weakTop≤ intrinsic F∧weakHalf≤firstPane.rate F
 | .front=>halfTop≤firstPane.rate F
 | .back=>halfTop≤ secondPane.rate F
 | .base=>True
theorem full_weak:weakTop≤topRate:=by norm_num[topRate,weakTop]
theorem half_weak:weakHalf≤halfTop:=by norm_num[weakHalf,halfTop]
theorem top_half{l:Pane}(ht:topRate≤ intrinsic F):halfTop≤l.rate F:=by
 have he:halfTop=3/4*topRate:=by norm_num[halfTop,topRate]
 rw[he,Pane.rate]
 exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
theorem Classified.sG{f:Family}(h:Classified f P)(hc:Recipe p E)
  (hu:f.strongG):baseLens.Screen p.G P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 exact⟨F,d,hF,by rw[hc.sg];exact h⟩
theorem Classified.sH{f:Family}(h:Classified f P)(hc:Recipe p E)
  (hu:f.strongH):firstPane.lens.Screen p.H P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.sh];exact top_half (l:=firstPane) h⟩
 exact⟨F,d,hF,by rw[hc.sh];exact h⟩
theorem Classified.sJ{f:Family}(h:Classified f P)(hc:Recipe p E)
  (hu:f.strongJ):secondPane.lens.Screen p.H P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.sh];exact top_half (l:=secondPane) h⟩
 exact⟨F,d,hF,by rw[hc.sh];exact h⟩
theorem Classified.g{f:Family}(h:Classified f P)(hc:Recipe p E)
  (hu:f.useG):baseLens.Screen p.g P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.wg];exact full_weak.trans h⟩
 exact⟨F,d,hF,by rw[hc.wg];exact h.1⟩
theorem Classified.h{f:Family}(h:Classified f P)(hc:Recipe p E)
  (hu:f.useH):firstPane.lens.Screen p.h P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.wh];exact half_weak.trans (top_half (l:=firstPane) h)⟩
 · exact⟨F,d,hF,by rw[hc.wh];exact h.2⟩
 exact⟨F,d,hF,by rw[hc.wh];exact half_weak.trans h⟩
end

/- AtlasClassify71 -/
section
theorem PlaneLaw.intrinsic_eq(h:PlaneLaw P F d):
  intrinsic F=(2*14448^2/88024^2*planeX F +
   14448*(2*73576-14448)/88024^2*planeY F)/Dual.V:=by
 rw[intrinsic,staticFee,h.index,area_formula]
 rfl
theorem first_eq(F:R):firstPane.rate F=3/4*intrinsic F+planeB F/(4*B):=by
 rw[Pane.rate,seed_wt]
 change 3/4*intrinsic F+(planeB F:ℚ)*88024/(4*((277199:ℕ)+1:ℚ))=_
 norm_num[B];ring
theorem second_eq(F:R):secondPane.rate F=3/4*intrinsic F+planeA F/(4*A):=by
 rw[Pane.rate,seed_wt]
 change 3/4*intrinsic F+(planeA F:ℚ)*88024/(4*((3611999:ℕ)+1:ℚ))=_
 norm_num[A];ring
theorem PlaneLaw.full(h:PlaneLaw P F d)
  (hc:2≤planeY F∨(1≤planeY F∧6≤planeX F)∨11≤planeX F):
  Classified .full P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change topRate≤ intrinsic F
 rw[h.intrinsic_eq,topRate,Dual.V]
 rcases hc with h₁|⟨h₁,h₂⟩|h₁
 · have:(2:ℚ)≤planeY F:=by exact_mod_cast h₁
   have hx:(1:ℚ)≤planeX F:=by
    have hle:planeY F≤planeX F:=by
     apply MvPolynomial.degreeOf_le_iff.mpr
     intro a ha
     apply le_trans _ (Finset.le_sup (f:=jetF slots) ha)
     change a 1≤a 0+a 1+a 2
     omega
    exact_mod_cast (show 1≤planeX F by omega)
   linarith only[this,hx]
 · have:(1:ℚ)≤planeY F:=by exact_mod_cast h₁
   have hv:(6:ℚ)≤planeX F:=by exact_mod_cast h₂
   linarith only[this,hv]
 have:(11:ℚ)≤planeX F:=by exact_mod_cast h₁
 linarith only[this,Nat.cast_nonneg (α:=ℚ) (planeY F)]
theorem PlaneLaw.weak(h:PlaneLaw P F d)(hy:1≤planeY F)
  (hx:5≤planeX F)(hb:1≤planeB F):Classified .weak P:=by
 have he:weakTop≤ intrinsic F:=by
  rw[h.intrinsic_eq,weakTop,Dual.V]
  have hy':(1:ℚ)≤planeY F:=by exact_mod_cast hy
  have hx':(5:ℚ)≤planeX F:=by exact_mod_cast hx
  linarith only[hx',hy']
 refine Or.inr ⟨F,d,h,he,?_⟩
 rw[first_eq]
 have hb':(1:ℚ)≤planeB F:=by exact_mod_cast hb
 unfold B weakHalf
 unfold weakTop at he
 norm_num
 linarith only[hb',he]
theorem PlaneLaw.front(h:PlaneLaw P F d)(hy:1≤planeY F)
  (hx:(1≤planeX F∧18≤planeB F)∨(2≤planeX F∧14≤planeB F) ∨
   (3≤planeX F∧10≤planeB F)∨(4≤planeX F∧6≤planeB F)):
  Classified .front P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change halfTop≤firstPane.rate F
 rw[first_eq,h.intrinsic_eq,halfTop,B,Dual.V]
 have hy':(1:ℚ)≤planeY F:=by exact_mod_cast hy
 rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  have u:=Nat.cast_le (α:=ℚ) |>.mpr h₁ <;>
  have v:=Nat.cast_le (α:=ℚ) |>.mpr h₂<;>norm_num<;>push_cast at u v<;>linarith only[u,v,hy']
theorem PlaneLaw.back(h:PlaneLaw P F d)(ha:500≤planeA F):Classified .back P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change halfTop≤ secondPane.rate F
 rw[second_eq,halfTop,A]
 have ha':(500:ℚ)≤planeA F:=by exact_mod_cast ha
 norm_num
 linarith only[ha',intrinsic_nn F]
end
section
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}

/- AtlasSurvey71 -/
section
structure Survey(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) (p:Parameters)
  (tab:Layers (val p.mass)):Prop where
 weights:Weigh N G C
 scale:ScaleEq G C E
 recipe:Recipe p E
 box:∀j,N.V j≤boxSpace slots Ω 88021 28892 limits
 five:Focus N (AlgHom.id Ω R) slots limits (unitC C) 5 tab
 base:Focus N (generic slots Ω) threeSlots (rest orderBoth limits) (unitC C) 3 tab
 left:Focus N (generic slotsS Ω) fourSlots (rest orderS limits) (unitC C) 4 tab
 right:Focus N (generic slotsT Ω) fourSlots (rest orderT limits) (unitC C) 4 tab
 raw:∀i<tab.n, ∃j:ℕ,(j:ℚ)/unitC C=tab.level i ∧
  tab.R i≤6*(finrank Ω (N.V j):ℚ)/(92151602049024 * ∏u,((limits u:ℚ)+1))
open Koala73.Slices Koala73.Slices.Orbit K1
open Koala6971.Order2 (Source2)
open Iris71.Certificate.Data
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h a₁ b₁:ℕ}{U₁:Submodule K1_14.L Source2}
theorem survey(d:Supply g w₀ Γ h U₁)(l:Scale h a₁ b₁)
  (h':Pattern U₁ h tab)(hc:Recipe p ((a₁:ℚ)/b₁)):
  Survey (l.net g w₀ Γ) (3*h*a₁) (3*h*b₁) (a₁/b₁) p tab:=by
 have hb:=l.pos
 have ha:0<a₁:=hb.trans l.heavy
 have hh:0<h:=by have:=l.low;omega
 refine⟨l.weigh g w₀ Γ,⟨by positivity,by positivity,?_⟩,hc,l.box g w₀ Γ,
  d.eyesAll l h',d.eyesBoth l h',d.eyesS l h',d.eyesT l h',?_⟩
 · push_cast;field_simp
 intro i hi
 rw[h'.num] at hi
 refine⟨b₁*(i+1),l.level h' i,?_⟩
 rw[h'.rank]
 exact d.bound_at l hi
end

/- AtlasStaticPlace71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static
variable{Q:Poly4}{H₀:Flow.Raw}
theorem Packet.presentation(pk:Packet g w₀ Γ h):
  ∃M:Data71, ∃D:Decode M Γ,M.overhead=h∧D.scalar=g:=by
 obtain⟨r,B,V,F,a,hC,hR,he,_⟩:=pk
 have hd:∀z∈Γ,(g z).natDegree≤131071+h:=by
  intro z hz
  have hb:=hC.degree z hz
  omega
 exact⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem Flow.Lift.less(h:Flow.Lift F H₀):H₀.support⊆F.support:=by
 have he:=h.small
 rwa[Flow.raw_support] at he
theorem Flow.Lift.four(h:Flow.Lift F H₀)(ht:degreeOf 4 F=0):
  ∃Q:Poly4,rename Fin.castSucc Q=H₀:=by
 apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
 intro i hi
 have hh:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
 have hc:degreeOf i H₀≤degreeOf i F:=by
  rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup];exact Finset.sup_mono h.less
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 exact(hh (Nat.eq_zero_of_le_zero (hc.trans ht.le))).elim
theorem Flow.Lift.fourCap(q:Flow.Lift F H₀)(h:rename Fin.castSucc Q=H₀)
  (hd:planeX F≤d)(hw:degreeOf 2 F=0)(hs:degreeOf 3 F=0):
  HasCap4 Q ((d,d,0,d),0):=by
 intro m hm
 have ht:emb45Exp m∈H₀.support:=by
  rw[←h,support_rename_of_injective (Fin.castSucc_injective 4)]
  exact mem_image.mpr ⟨m,hm,rfl⟩
 have hu:=q.less ht
 have hj:jetF slots (emb45Exp m)≤d:=(Finset.le_sup hu).trans hd
 have hy:emb45Exp m (2:Fin 4).castSucc≤0:=degreeOf_le_iff.mp hw.le _ hu
 have hv:emb45Exp m (3:Fin 4).castSucc≤0:=degreeOf_le_iff.mp hs.le _ hu
 change emb45Exp m (0:Fin 4).castSucc+emb45Exp m (1:Fin 4).castSucc +
  emb45Exp m (2:Fin 4).castSucc≤d at hj
 simp only[emb45Exp_apply_castSucc] at hj hy hv
 simp only[Support4Cap,Set.mem_ofPred_eq]
 omega
theorem eval_four(H:Poly4)(x:Fin 5→BaseField):
  eval x (rename Fin.castSucc H)=eval (x ∘ Fin.castSucc) H:=by
 have hh:(eval x).comp (rename Fin.castSucc:Poly4 →ₐ[BaseField] Flow.Raw).toRingHom =
   eval (x ∘ Fin.castSucc):=by
  ext<;>simp
 exact DFunLike.congr_fun hh H
theorem eval_static(M:Data71)(D:Decode M Γ)(hd:D.scalar=g)
  (w₀ z:K)(hs:∀m∈Q.support,m 3=0):
  eval (staticJetPoint M D z) Q=eval (physicalPoint g w₀ z) (rename Fin.castSucc Q):=by
 rw[eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
 refine sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · rfl
 change _^m 3=_^m 3
 rw[hs m hm,pow_zero,pow_zero]
end
end
end Iris71.Geo
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticPlane71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static
variable{Q:Poly4}{H₀:Flow.Raw}
theorem static_plane_count(pk:Packet g w₀ Γ h)(ht:Tuning c h)(hs:Γ'⊆Γ)
  (hn:F≠0)(hw:degreeOf 2 F=0)(hf:Fixed F)(hd:planeX F<p7000)
  (hz:∀z∈Γ',aeval (point g w₀ z) F=0):
  (Γ'.card:ℚ)≤546500*(planeX F:ℚ)^2:=by
 obtain⟨H,q⟩:=Flow.choose_lift hn
 obtain⟨Q,hQ⟩:=q.four hf.2
 have he:Q≠0:=by intro hh;rw[hh,map_zero] at hQ;exact q.live hQ.symm
 have hc:=q.fourCap hQ le_rfl hw hf.1
 obtain⟨M,D,hm,hD⟩:=pk.presentation
 apply static_lower_count M D (hm.symm ▸ ht.low) (hm.symm ▸ ht.high) hd he hc hs
 intro z h'
 rw[eval_static M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
 exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

/- IrisGeoStaticSlice -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h:ℕ}{m n:ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem fixed_cut(c:Ω):v 3-MvPolynomial.C c∈S:=by
 rw[S_varied]
 apply sub_mem (varied_var _)
 rw[show MvPolynomial.C c=algebraMap Ω R c from rfl,Algebra.algebraMap_eq_smul_one]
 exact Submodule.smul_mem _ _ (varied_good _).1
theorem static_width(hb:SpanBudget C m n)(h:Parent Z₀ false)(hf:PairFull Z₀)
  (hl:Z₀≤C)(hi:¬ PairFull C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (hn:Γ.Nonempty):
  ∃f:PairRing,fromPair f≠0∧fromPair f∈C ∧
   (planeX (fromPair f):ℚ)≤ mixed C [B₁,S]:=by
 obtain⟨z,hz'⟩:=hn
 let u:R:=v 3-MvPolynomial.C (point G s z 3)
 have hu:u∉C:=hb.seed _
 obtain⟨L,hL⟩:=proper_cut hb.prime hu (show dim C=1+1 from hb.size)
 let e:=aeval (R:=Ω) (point G s z)
 obtain⟨J,hJ,hj⟩:=div_hit hL hb.prime hb.size hu (RingHom.ker_isPrime e)
  (fun _ hm=>hz z hz' _ hm) (by rw[RingHom.mem_ker];simp[e,u])
 obtain⟨hp,hc,he,hd⟩:=hL.has J hJ
 have hg:=hc hb.graph
 have hs:¬ Nonconstant J 3:=fun hh=>hh _ he
 have hv:=hr J hp hd hc hs hg z hz' (fun _ hm=>hj hm)
 obtain⟨f,hn,hf',hw⟩:=pair_equation hp hd hv
 have ha:=component_cut hb.prime hb.size hu hp hd hc he
  (proper1 (frame_good 1 1)) rfl S_good (fixed_cut _)
 rw[swap2 hb.size.le S_good (frame_good ..)] at ha
 rw[←static_slice h hf hb.prime hl hi hp hd hc hg hs] at hf'
 exact⟨f,hn,hf',hw.trans ha⟩
theorem static_paid{h₀:ℕ}(hb:SpanBudget C m n)(h:Parent Z₀ false)(hf:PairFull Z₀)
  (hl:Z₀≤C)(hi:¬ PairFull C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (pk:Packet G s t h₀)(ht:Tuning P h₀)(hΓ:Γ⊆t)(hm:m≤20000):
  (Γ.card:ℚ)≤curveRate m*mixed C [B₂,S]:=by
 have hs:=positive2 hb.size.le (frame_good 2 2) S_good
 have hm₀:=(hb.lower.trans hb.value).trans hb.order
 rcases Γ.eq_empty_or_nonempty with he|he
 · rw[he,Finset.card_empty,Nat.cast_zero,curveRate];positivity
 obtain⟨f,hn,he',hw⟩:=static_width hb h hf hl hi hz hr he
 have h₁:=hw.trans hb.jet
 have h₂:2*(planeX (fromPair f):ℚ)≤ mixed C [B₂,S]:=
  (mul_le_mul_of_nonneg_left hw (by norm_num:(0:ℚ)≤2)).trans
   (jet_index (proper1 S_good) hb.size.le)
 have hd:planeX (fromPair f)<p7000:=by
  exact_mod_cast ((h₁.trans hm).trans_lt (show(20000:ℚ)<p7000 by norm_num[p7000]))
 apply(static_plane_count pk ht hΓ hn (pair_excludes f 2 le_rfl)
  ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ hd
  (fun z h'=>hz z h' _ he')).trans
 unfold curveRate
 linarith only[mul_le_mul h₁ h₂ (by positivity) hm₀]
end

/- IrisGeoDirectPayment -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem graph_vertical(h:Parent Z₀ false)(hf:PairFull Z₀)
  (hp:C.IsPrime)(hd:dim C=2)(hl:Z₀≤C)(he:pEquation∈C)
  (hs:¬ Nonconstant C 3)(hz:On G s C Γ):
  (Γ.card:ℚ)≤ mixed C [B₂,B₁]:=by
 have hi:PairFull C:=by
  by_contra hi
  have hh:=static_drop h hf hp hl hi
  rw[fixed_dimension hp he hs,hd] at hh
  norm_num at hh
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 have hv (z:K) (hx:z∈Γ):point G s z 3=c:=by
  have hh:=hz z hx _ hc
  simpa only[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] using hh
 have ht:Γ.card≤1:=Finset.card_le_one.mpr (fun x hx y hy=>
  seed_injective G s ((hv x hx).trans (hv y hy).symm))
 have ht':(Γ.card:ℚ)≤1:=by exact_mod_cast ht
 linarith only[ht',hi.width hp hd,jet_index (proper1 (frame_good 1 1)) hd.le]
def ParentProbe(Z₀:Ideal R)(F:R):=
 0<planeY F→ ∃Q N D,Probe Z₀ F Q N D∧Q∉Z₀
theorem graph_paid(q:PlaneLaw Z₀ F d)(hp:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3)
  (hx:1≤planeX F)(ha:planeA F<p7000)(hb:1≤planeB F)
  (hg:degreeG Z₀=g)(h₁:g≤3400)(hj:degreeJ Z₀≤300000)
  (h₂:(planeX F:ℚ)*degreeJ Z₀≤570000000)(hp':ParentProbe Z₀ F)
  (pk:Packet G s t h)(ht:Tuning P h)(hc:Frame P η)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:Fare P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l):
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀):=by
 obtain⟨L,hL⟩:=proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀=2+1 from hp.size)
 have hfee:=((graph_fee hp.size).trans hg).le
 have hd:=depth_order hp.size
 have h₀:=(Nat.cast_nonneg _).trans (depth_height q)
 have hpos:=hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
 have hpos':=(reciprocal_eighth k).trans hpos.2.2
 have hpos'':=(reciprocal_nn k).trans hpos'
 have hw:0≤curveRate (depthM Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(depth_global q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤planeX F:=by exact_mod_cast hx
 have ha':0≤planeHeight F:=by unfold planeHeight;positivity
 apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':Nonconstant C 3
 · have hb':=graph_span hL hp.prime hp.size hp.seeds hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*depthM Z₀ by unfold depthM;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:PairFull C
   · have hu:=regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.charge h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=static_paid hb' hp (moving_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
 have hu:=graph_vertical hp (moving_full q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
   (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end

/- IrisGeoRidge -/
section
variable{Z₀ J:Ideal R}{f:JetRing}{a b:ℕ}
local notation "v" => MvPolynomial.X
structure Ridge(Z₀ J:Ideal R):Prop where
 prime:J.IsPrime
 dim_one:dim J=1
 parent:Z₀≤J
 graph:pEquation∈J
 seed:¬ Nonconstant J 3
 value:¬ Nonconstant J 0
 slope:¬ Nonconstant J 1
def ridgeEval(a b:Ω):JetRing →ₐ[Ω] Polynomial Ω:=
 aeval ![Polynomial.C a,Polynomial.C b,Polynomial.X]
theorem ridge_deriv(a b:Ω)(f:JetRing):
  ridgeEval a b (pderiv 2 f)=(ridgeEval a b f).derivative:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[pderiv_C,map_zero,ridgeEval,aeval_C]
  exact(Polynomial.derivative_C).symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
   map_mul,Polynomial.derivative_mul]
  have hh:ridgeEval a b (pderiv 2 (v i))=(ridgeEval a b (v i)).derivative:=by
   fin_cases i<;>simp[pderiv_X,ridgeEval]
  rw[hh];ring
theorem Ridge.third(q:Ridge Z₀ J):Nonconstant J 2:=by
 obtain⟨i,hi⟩:=some_varies q.prime (by rw[q.dim_one];decide)
 fin_cases i
 · exact(q.value hi).elim
 · exact(q.slope hi).elim
 · exact hi
 · exact(q.seed hi).elim
 exact(graph_fourth q.graph q.seed hi).elim
theorem Ridge.cut(q:Ridge Z₀ J)(hf:JetLaw Z₀ f b a):
  pderiv 2 f∈jetIdeal J:=by
 let:J.IsPrime:=q.prime
 let φ:=geomPoint J
 have hφ (x:R):x∈J↔φ x=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>x∈I) (ker_geomPoint J).symm)
 obtain⟨u,hu⟩:=not_forall_not.mp q.value
 obtain⟨w,hw⟩:=not_forall_not.mp q.slope
 rw[hφ,map_sub,sub_eq_zero] at hu hw
 let ψ:=Polynomial.aeval (R:=Ω) (φ (v 2))
 have hh:φ.comp fromJet=ψ.comp (ridgeEval u w):=by
  ext i
  unfold ψ
  rw[AlgHom.comp_apply,fromJet,rename_X,AlgHom.comp_apply,ridgeEval,aeval_X]
  fin_cases i
  · change φ (v 0)=Polynomial.aeval _ (Polynomial.C u)
    rw[Polynomial.aeval_C]
    exact hu.trans (φ.commutes u)
  · change φ (v 1)=Polynomial.aeval _ (Polynomial.C w)
    rw[Polynomial.aeval_C]
    exact hw.trans (φ.commutes w)
  change φ (v 2)=Polynomial.aeval _ Polynomial.X
  rw[Polynomial.aeval_X]
 have he (g:JetRing):g∈jetIdeal J↔ridgeEval u w g=0:=by
  change fromJet g∈J↔_
  rw[hφ,show φ (fromJet g)=ψ (ridgeEval u w g) from DFunLike.congr_fun hh g]
  exact⟨transcendental_iff.mp (coordinate_trans hφ q.third) _,fun h=>by rw[h,map_zero]⟩
 rw[he,ridge_deriv,(he _).mp (q.parent hf.mem),map_zero]
end
end

/- IrisGeoRidgeArea -/
section
variable{Z₀ J:Ideal R}{f:JetRing}{a b d:ℕ}{F:R}{W:Ideal JetRing}
local notation "std" => standard (Fin 3) Ω
theorem jet_width(f:JetRing):planeX (fromJet f)=f.totalDegree:=by
 rw[planeX,jet_weight,wt,totalDegree]
 apply Finset.sup_congr rfl
 intro m hm
 change m 0+m 1+m 2=m.degree
 rw[Finsupp.degree_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_two]
 exact add_assoc _ _ _
theorem static_width_bound(f:JetRing):
  Link.c θ*f.totalDegree≤ staticFee slots (fromJet f):=by
 rw[staticFee,area_formula,←jet_width,planeX]
 apply le_add_of_le_of_nonneg
 · exact le_of_eq (by norm_num[Link.c,θ])
 positivity
theorem jet_size(hf:JetLaw Z₀ f b a)(hi:0<degreeI Z₀):
  (f.totalDegree:ℚ)≤degreeI Z₀/Link.c θ:=by
 have hp:0<b:=by
  by_contra! hb
  rw[hf.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 apply(le_div_iff₀ (Link.c_pos Dual.slope)).mpr
 rw[mul_comm,hf.degreeI_eq]
 exact(static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_positive(hf:JetLaw Z₀ f b a)(q:PlaneLaw Z₀ F d)(hb:1≤planeB F):
  0<degreeOf 2 f:=by
 by_contra! h₀
 have hw:degreeOf 2 (fromJet f)=0:=by
  change degreeOf (xSlot slots 2) (rename (xSlot slots) f)=0
  rw[degreeOf_rename_of_injective jet_inj]
  exact Nat.eq_zero_of_le_zero h₀
 have hh:=var_dvd 4 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
 rw[(fixed_jet f).2] at hh
 exact(not_le_of_gt hb) hh
theorem static_partial(hf:JetLaw Z₀ f b a)(hw:0<degreeOf 2 f)
  (hd:f.totalDegree<p7000):pderiv 2 f∉jetIdeal Z₀∧(pderiv 2 f).totalDegree≤f.totalDegree:=by
 have hn:pderiv 2 f≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
 have ht:=partial_smaller hn
 rw[hf.equation,Ideal.mem_span_singleton]
 exact⟨fun h=>ht.not_ge (totalDegree_le_of_dvd_of_isDomain h hn),ht.le⟩
theorem jet_line_pos(hp:W.IsPrime)(hd:dim W=1):1≤ mixed W [std]:=by
 have hh:=deg_positive hp.ne_top (standard_good (Fin 3) Ω) (standard_ample _ _)
 rw[deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
 have ht:0<symbol W [std]:=by exact_mod_cast hh
 unfold mixed
 exact_mod_cast (show 1≤ symbol W [std] by omega)
theorem static_area(h:Parent Z₀ false)(hf:JetLaw Z₀ f b a):
  mixed (jetIdeal Z₀) [std,std]=f.totalDegree:=by
 have ht:=ordinary_deg (jetIdeal Z₀)
 have hd:dim (jetIdeal Z₀)=2:=h.jets
 have hn:f≠0:=fun e=>hf.prime.ne_zero (by rw[e,map_zero])
 rw[deg,hd,List.replicate_succ,List.replicate_succ,List.replicate_zero,hf.equation,
  affineDegree_span_singleton hn] at ht
 rw[hf.equation];exact ht
theorem static_lines{L:List (Ideal JetRing)}(h:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hL:Divisor (jetIdeal Z₀) (pderiv 2 f) 1 L)(ht:(pderiv 2 f).totalDegree≤f.totalDegree):
  (L.map (fun W=>mixed W [std])).sum≤(f.totalDegree:ℚ)^2:=by
 have hd:dim (jetIdeal Z₀)=2:=h.jets
 have hv:=standard_good (Fin 3) Ω
 have hl:ProperList [std]:=by simpa[ProperList] using hv
 have hm:pderiv 2 f∈std^f.totalDegree:=by
  rw[standard_pow,mem_restrictTotalDegree];exact ht
 have hh:=hL.globals [std] _ hl rfl (hv.pow _) hm
 rw[mixed_pow hl hd.le hv,static_area h hf,←sq] at hh
 exact hh
end

/- IrisGeoRidgeCost -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{Z₀ J J':Ideal R}{f:JetRing}{a b:ℕ}
variable{G:Decoders}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
def ridgeSamples(Z₀:Ideal R)(G:Decoders)(s:K)(Γ:Finset K):Finset K:=
 Γ.filter (fun z=> ∃J,Ridge Z₀ J∧atPrime G s J z)
def ridgeOn(Z₀:Ideal R)(G:Decoders)(s:K)(Γ:Finset K)(W:Ideal JetRing):Finset K:=
 Γ.filter (fun z=> ∃J,Ridge Z₀ J∧atPrime G s J z∧jetIdeal J=W)
theorem clear_rest(Z₀:Ideal R)(G:Decoders)(s:K)(Γ:Finset K):
  Clear Z₀ G s (Γ \ ridgeSamples Z₀ G s Γ):=by
 intro J hj hd hl hs he z hz ha
 by_contra! hn
 exact(Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,J,
  ⟨hj,hd,hl,he,hs,hn.1,hn.2⟩,ha⟩)
theorem Ridge.common(q:Ridge Z₀ J)(hx:atPrime G s J x)(hy:atPrime G s J' y)
  (he:jetIdeal J=jetIdeal J'):point G s x 0=point G s y 0:=by
 obtain⟨c,hc⟩:=not_forall_not.mp q.value
 have hh:v 0-MvPolynomial.C c∈jetIdeal J:=by
  rw[jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C];exact hc
 rw[he,jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C] at hh
 have hv:=hx _ hc
 have hw:=hy _ hh
 simp only[map_sub,aeval_X,aeval_C,sub_eq_zero] at hv hw
 exact hv.trans hw.symm
theorem ridge_single(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (Z₀:Ideal R)(W:Ideal JetRing):(ridgeOn Z₀ G s Γ W).card≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=pk.input ht.low ht.high
 apply Finset.card_le_one.mpr
 intro x hx y hy
 obtain⟨hx₀,J,q,hx₁,hx₂⟩:=Finset.mem_filter.mp hx
 obtain⟨hy₀,J',_,hy₁,hy₂⟩:=Finset.mem_filter.mp hy
 have hh:=q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
 exact Quartz71.Curve.decoder_inj hp Quartz71.Curve.value (hΓ hx₀) (hΓ hy₀)
  ((algebraMap BaseField Ω).injective hh)
theorem ridge_bound(hp:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hw:0<degreeOf 2 f)(hd:f.totalDegree<p7000)
  (pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t):
  ((ridgeSamples Z₀ G s Γ).card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨hn,hm⟩:=static_partial hf hw hd
 have hd₀:dim (jetIdeal Z₀)=1+1:=hp.jets
 obtain⟨L,hL⟩:=proper_cut (hp.prime.comap fromJet) hn hd₀
 apply le_trans _ (static_lines hp hf hL hm)
 rw[←one_mul ((ridgeSamples Z₀ G s Γ).card:ℚ)]
 apply list_count (f:=ridgeOn Z₀ G s Γ) _ zero_le_one
 · intro W hW
   obtain⟨hw,_,_,hd'⟩:=hL.has W hW
   rw[one_mul]
   exact le_trans (by exact_mod_cast ridge_single pk ht hΓ Z₀ W) (jet_line_pos hw hd')
 intro z hz
 obtain⟨hz',J,q,hj⟩:=Finset.mem_filter.mp hz
 have hi:=(fixed_dimension q.prime q.graph q.seed).trans q.dim_one
 exact⟨jetIdeal J,hL.full _ (q.prime.comap fromJet) (fun _ h=>q.parent h)
  (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem clear_samples(hp:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<degreeI Z₀)(hu:degreeI Z₀≤19000)
  (pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(degreeI Z₀/Link.c θ)^2:=by
 have hj:=jet_size hf hi
 have hd:f.totalDegree<p7000:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
  exact_mod_cast he.trans_lt (show(19000:ℚ)/Link.c θ<p7000 by norm_num[Link.c,θ,p7000])
 have hh:=(ridge_bound hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
 have ha:ridgeSamples Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
end Iris71.Geo.Flow
end
end
end

/- IrisGeoDebit -/
section
namespace Iris71.Geo
open Iris71.Dual
def debit(ρ:Entry):ℚ:=
 550000*(ρ.G/θ)^2+(ρ.I/Link.c θ)^2+4*(ρ.R/Link.c θ)^2 +
  12*(Census.p*ρ.I+ρ.R)/(2*Plane.a θ)+100000000*(ρ.G+ρ.H+ρ.J)
end Iris71.Geo
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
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
variable[Infinite F]
variable{g:ℚ}

/- AtlasInside71 -/
section
omit [Fintype σ] [Fintype τ] [Infinite F] in
theorem height_anti(hu:0<Λ)(N:Net K σ)(π:A →ₐ[K] B)(h:J≤P):
  height N π Λ P≤height N π Λ J:=
 div_le_div_of_nonneg_right (Nat.cast_le.mpr (N.anti (Ideal.comap_mono h))) hu.le
theorem Clocked.inside(H:Clocked N π D Λ)(hW:0<W)(hD:Good D)
  (hp:P.IsPrime)(hd:dim P=j)(hj:j≤n)(hdim:Fintype.card τ=n)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U,Site N π D Λ W n (L i) (z i) (q i) (k i) (low i))
  (hc:∀i∈U, ∃m:ℕ, ∃Q:Probe N π (L i) n m,
   q i*W/Λ^(n-k i)*m≤deg (L i) D∧g≤Q.T.mass j P)
  (hh':∀i∈U, ∀u<n,k i≤u→z i≤low i (u+1))
  (hy:∀i∈U,low i n≤height N π Λ P)(ha:∀i∈U,z i≤a):
  (∑i∈U,rise a (z i) (low i) (q i) (k i) j)*W/Λ^(n-j)*g≤deg P D:=by
 choose m Q hm using fun i:U=>hc i i.property
 have hr:=make_route (U:=U.attach) (z:=fun i=>z i) (low:=fun i=>low i) Q H.unit hW hD H.cap
  (fun i _ k _ h=>Subtype.ext (hn i i.property k k.property h))
  (fun i _=>(hh i i.property).ceiling)
  (by
   intro i _ J hJ hlt hs
   rcases hs.lt_or_eq with hs|hs
   · exact(hh i i.property).depth J hJ hlt hs
   have he:=prime_eq_of_dim (show(⊥ : Ideal B).IsPrime from inferInstance) hJ.ne_top bot_le
    (by rw[dim_zero_ideal,hdim,hs])
   rw[hs,←he]
   exact(hy i i.property).trans (height_anti H.unit N π bot_le))
 have hu:BaseRates U.attach (fun i=>(Q i).T) D Λ W n
   (fun i=>z i) (fun i=>low i) (fun i=>q i) (fun i=>k i):=by
  refine⟨fun i _=>(hh i i.property).nonneg,?_,?_,fun i _=>hh' i i.property⟩
  · intro i _;rw[(Q i).center];exact(hh i i.property).size
  intro i _
  rw[(Q i).center]
  have ht:=(Q i).bound
  rw[(hh i i.property).size] at ht
  refine le_trans (mul_le_mul_of_nonneg_left ht ?_) (hm i).1
  exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
 rw[←Finset.sum_attach,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
 refine le_trans ?_ (hr.cut hp hd hj (hu.rates (fun i _=>ha i i.property)))
 apply sum_le_sum
 intro i hi
 rw[←div_eq_mul_inv]
 exact mul_le_mul_of_nonneg_left (hm i).2 (div_nonneg (mul_nonneg
  (hu.gain_nonneg hi (ha i i.property) hj) hW.le) (pow_pos H.unit _).le)
end

/- AtlasSingle71 -/
section
theorem Clocked.single(H:Clocked N π D Λ)(hD:Good D)(hE:Good E)
  (hp:P.IsPrime)(hd:dim P=j+1)(hm:(0:ℚ)< m)
  (hg:0≤g)(hy:0≤x)(ha:a+x≤height N π Λ P)
  (hn:Set.InjOn L U)(hh:∀i∈U,dim (L i)=j)
  (hc:∀i∈U, ∃Q:Probe N π (L i) n m,g≤Q.T.mass (j+1) P)
  (ht:∀i∈U,height N π Λ (L i)≤a)
  (he:∀i∈U,q i=deg (L i) E):
  (∑i∈U,q i)*x*Λ*g≤ mixed P (D :: List.replicate j E)*m:=by
 choose Q hQ using fun i:U=>hc i i.property
 let t:=N.top (P.comap π)
 have hbound:=N.top_le (P.comap π)
 obtain⟨f,hf,h₀⟩:=N.witness hp le_rfl
 have hfi:π f∈panel N π t:=change_enlarged F hf
 obtain⟨S,hS⟩:=proper_cut hp h₀ hd
 have hsz:=fun I hI=>(hS.has I hI).2.2.2
 have htot:fee E S≤ mixed P (D :: List.replicate j E):=by
  rw[fee_eq hsz]
  exact hS.globals _ D (ProperList.replicate hE j) (List.length_replicate ..) hD (H.cap t hbound hfi)
 rw[←div_le_iff₀ hm,←Finset.sum_attach,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
  div_eq_mul_inv,Finset.sum_mul]
 refine le_trans (collect (T:=fun i:U=>(Q i).T) (v:=fun i=>q i/(m:ℚ)) hE
  (fun I hI=>⟨(hS.has I hI).1,hsz I hI⟩) ?_ ?_ ?_ ?_) htot
 · intro i _
   rw[(Q i).center]
   exact hh i i.property
 · intro i _ k _ h
   dsimp only at h
   rw[(Q i).center,(Q k).center] at h
   exact Subtype.ext (hn i.property k.property h)
 · intro i _
   rw[(Q i).center]
   have hb:=(Q i).bound
   rw[hh i i.property] at hb
   rw[he i i.property]
   exact(mul_le_mul_of_nonneg_left hb (div_nonneg (deg_nonneg hE _) hm.le)).trans
    (div_mul_cancel₀ _ hm.ne').le
 intro i _
 have hn':0≤q i:=by rw[he i i.property];exact deg_nonneg hE _
 have hg':x*Λ≤((t-N.top ((L i).comap π):ℕ):ℚ):=by
  rw[←le_div_iff₀ H.unit]
  have hu:=division_gap H.unit ha (ht i i.property)
  rw[add_sub_cancel_left] at hu
  exact hu
 have hb:=hS.germs (Q i).T _ ((Q i).level _ hbound _ hfi)
 rw[show q i*x*Λ*g*(m:ℚ)⁻¹=q i/m*(x*Λ*g) by ring]
 exact mul_le_mul_of_nonneg_left ((mul_le_mul hg' (hQ i) hg (Nat.cast_nonneg _)).trans hb)
  (div_nonneg hn' hm.le)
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

/- AtlasFamily71 -/
section
namespace Pane
variable(p:Pane)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem cash_eq(hr:0≤r)(hk:k≤1):
  rise (z+r) (baseTime z b k) (childFloor (z+r) z s r) x k 2=share b k r x:=by
 interval_cases k<;>simp[rise,baseTime,childFloor,min_eq_right (show z≤z+r by linarith),share]
 <;>ring
theorem W_positive:(0:ℚ)<p.W:=by
 rw[p.W_expr]
 have:=p.β_pos
 have:=Dual.V_pos
 positivity
theorem mass_positive(hs:ScaleEq G C E)(axis:Bool):
  (0:ℚ)<normal2 axis G C:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have hg:=hs.large
 cases axis<;>simp only[normal2,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,hs.ratio]<;>positivity
theorem inside(q:Weigh N G C)(hs:ScaleEq G C E)(hs':0≤ s)(hb:0≤b)
  (hr:0≤r)(hF:Clocked N p.π p.D (unitC C))
  (hP:Parent P axis)(ha:z+r≤age N C P)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,Later N C (M i) (d₀ i) z s b r)
  (hh:∀i∈U₀,P≤M i):
  (∑i∈U₀,p.payment E b r (M i) (d₀ i))≤p.actual E axis P/(E*Dual.V):=by
 have hi:=p.ind hP.prime hP.seeds
 have hd:dim (p.image P)=2:=Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
 have hz (i:ι):baseTime z b (d₀ i)≤z:=by unfold baseTime;split<;>linarith
 have he:=hF.inside (W:=p.W) (a:=z+r) (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀)
  (z:=fun i=>baseTime z b (d₀ i)) (low:=fun _=>childFloor (z+r) z s r)
  (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
  (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
  (fun i h=>p.site_child q hs (hp i h) (ht i h) (z+r))
  (by
   intro i h
   obtain⟨Q,hQ⟩:=p.child_probe q (hp i h)
   exact⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
  (by
   intro i h j hj _
   apply(hz i).trans
   interval_cases j<;>simp[childFloor]<;>linarith)
  (by
   intro i h
   rw[p.height_eq hP.prime hi]
   exact ha) (fun i _=>(hz i).trans (by linarith))
 have hfix:(∑i∈U₀,rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
   (p.cost E (M i) (d₀ i)) (d₀ i) 2)= ∑i∈U₀,p.payment E b r (M i) (d₀ i):=
  sum_congr rfl (fun i h=>cash_eq hr (hp i h).small)
 rw[hfix,←p.weight_parent hs hP] at he
 exact(le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
  (le_of_mul_le_mul_right he (mass_positive hs axis))) p.W_positive)
end Pane
end
section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}

/- AtlasStated71 -/
section
def live(I:Finset κ)(M:κ→Ideal R):=I.filter fun i=>M i≠ ⊥
structure Stated(N:Net Ω (Fin 5)) (C:ℕ) (E s:ℚ)
  (P:Ideal R)(axis:Bool)(ρ:Entry):Prop where
 basic:ρ.Basic
 zero:P= ⊥ → ρ.family= .base∧ρ.G=0∧ρ.H=0∧ρ.J=0
 parent:P≠ ⊥ → Parent P axis
 early:P≠ ⊥ → Early N C P (val 250000) s ρ.t
 degree:P≠ ⊥ → ρ.G=baseLens.bill E axis P
 height:P≠ ⊥ → ρ.H=firstPane.actual E axis P
 reverse:P≠ ⊥ → ρ.J=secondPane.actual E axis P
 front:ρ.G/2≤ρ.H
 required:ρ.family≠ .base→smallFront*ρ.H≤ρ.N∧smallBack*ρ.J≤ρ.N
 kind:Classified ρ.family P
structure Board(N:Net Ω (Fin 5)) (C:ℕ) (E s:ℚ)
  (U₀:Finset κ)(M:κ→Ideal R)(ax:κ→Bool)(u:κ→Entry):Prop where
 has:∀i∈U₀,Stated N C E s (M i) (ax i) (u i)
 inj:Set.InjOn M (live U₀ M)
theorem extend_coarse{S₀:ℚ}(h:CoarseSource rows z s S₀ B₀ w t)
  (he:∀i∈B₀,w i=count i)(hz:∀i∈U₀,i∉B₀→count i=0)
  (hn:∀i∈U₀,0≤count i):CoarseSource rows z s S₀ U₀ count t:=by
 refine⟨hn,h.start,h.gap,?_⟩
 intro I hI hm i hi hr ht
 have hsum (g:κ→ℚ):(∑j∈I ∩ B₀,w j*g j)= ∑j∈I,count j*g j:=by
  refine Eq.trans (sum_congr rfl (g:=fun j=>count j*g j) (fun j hj=> ?_)) ?_
  · rw[he j (mem_inter.mp hj).2]
  exact sum_subset inter_subset_left (by
   intro j hj hn'
   rw[hz j (hI hj) (fun h=>hn' (mem_inter.mpr ⟨hj,h⟩)),zero_mul])
 have hw:0 < ∑j∈I ∩ B₀,w j:=by
  have he':=hsum (fun _=>1)
  simp only[mul_one] at he'
  rwa[he']
 obtain⟨P,hP⟩:=h.layer _ inter_subset_right hw i hi hr ht
 refine⟨P,?_⟩
 unfold parentDebit at *
 rw[hsum] at hP
 exact hP
theorem Board.coarse(h:Board N C E (val p.gap) U₀ M ax u)
  (ss:Survey N G C E p tab)(l:Pane)
  (hF:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hw:∀i∈U₀,0≤w i)
  (ha:∀i∈U₀,M i≠ ⊥ → w i=l.actual E (ax i) (M i))
  (hz:∀i∈U₀,M i= ⊥ → w i=0):
  CoarseSource tab (val 250000) (val p.gap) (p.G.E*p.G.V) U₀ w (fun i=>(u i).t):=by
 rw[ss.recipe.G.heavy,ss.recipe.G.volume]
 have hp (i) (hi:i∈live U₀ M):=h.has i (mem_filter.mp hi).1
 have hn (i) (hi:i∈live U₀ M):M i≠ ⊥ := (mem_filter.mp hi).2
 have hc:=l.coarse (f:=ax) (t:=fun i=>(u i).t) ss.weights ss.scale (Dual.val_nn _)
  ss.recipe.gap hF h.inj (fun i hi=>(hp i hi).parent (hn i hi))
  (fun i hi=>(hp i hi).early (hn i hi)) (fun i hi=>(hp i hi).basic.time)
 refine extend_coarse hc (fun i hi=>(ha i (mem_filter.mp hi).1 (hn i hi)).symm) ?_ hw
 exact fun i hi h'=>hz i hi (by by_contra hn;exact h' (mem_filter.mpr ⟨hi,hn⟩))
end

/- AtlasSurfaceN71 -/
section
local instance:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem Surface.degree_base(hj:Surface J):
  deg (J.map (generic slots Ω)) baseBox=surfaceN J:=by
 have hd:=generic_dimension slots hj.prime (independent_slots hj.seeds)
 rw[hj.size,Fintype.card_fin] at hd
 rw[deg,show dim (J.map (generic slots Ω))=0 by omega,List.replicate_zero]
 exact(mixed_slots hj.prime hj.seeds (l:=[]) (by simp[ProperList]) hj.size.le).symm
theorem count_cancel(hs:ScaleEq G C E)(h:
  x*r*unitC C*normal2 axis G C≤88024*degreeG P*((C*C*G:ℕ):ℚ)):
  x*r≤ multiplier axis E*degreeG P:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have hm:=Pane.mass_positive hs axis
 apply le_of_mul_le_mul_right _ (show 0<unitC C*normal2 axis G C from mul_pos hs.fac hm)
 rw[←mul_assoc]
 refine h.trans_eq ?_
 push_cast
 rw[hs.ratio,Atlas71.Physical.factor]
 linear_combination -(88024*C*degreeG P)*hs.mass axis
theorem Survey.surfaceN_bound(ss:Survey N G C E p tab)
  (hp:Parent P axis)(hj:Surface J)(h₀:0≤r)(ht:z+r≤age N C P)
  (hu:age N C J≤z)(he:P≤J):
  surfaceN J*r≤ multiplier axis E*degreeG P:=by
 let π:=generic slots Ω
 have hP:=baseLens.prime hp
 have hdim:dim (P.map π)=0+1:=baseLens.dim_eq hp
 have hp':=baseLens.center hp
 have hJ:=generic_prime slots hj.prime (independent_slots hj.seeds)
 have hd:=generic_dimension slots hj.prime (independent_slots hj.seeds)
 rw[hj.size,Fintype.card_fin] at hd
 have hc:dim (J.map π)=0:=by unfold π;omega
 have ht':z+r≤height N π (unitC C) (P.map π):=by
  change z+r≤height N baseLens.π _ (baseLens.image P)
  rw[height,hp'];exact ht
 have hu':height N π (unitC C) (J.map π)≤z:=by
  rw[height,show(J.map π).comap π=J from hJ.2];exact hu
 have q:=ss.weights
 have hx:=q.two (restricted slots Ω) hJ.1 (by rw[hJ.2];exact hj.light)
  (by rw[hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw[hJ.2,hj.size];exact congrArg (·+2) hc) rfl
 rw[hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
 obtain⟨Q,hQ⟩:=hx
 have hr:=hQ (P.map π) hP (Ideal.map_mono he)
  (by change dim ((baseLens.image P).comap baseLens.π)=_;rw[hp',hp.size,hdim]) (by omega)
 change ∀a,NormalFloor ((baseLens.image P).comap baseLens.π) N.w
  (dim (P.map π)+2) a→(a:ℚ)≤Q.T.mass (dim (P.map π)) (P.map π) at hr
 rw[hp',hdim] at hr
 have hm:=hr _ (q.floor hp)
 have hG:(0:ℚ)<G:=ss.scale.ratio.symm ▸ mul_pos ss.scale.large (Nat.cast_pos.mpr ss.scale.pos)
 have hC:=q.pos
 have h:=ss.base.clock.single (U:=univ (α:=Unit)) (L:=fun _=>J.map π) (q:=fun _=>surfaceN J)
  (m:=C*C*G) (E:=baseBox) (n:=3) (padded_good ..) (padded_good ..)
  hP hdim (by push_cast;positivity) (Pane.mass_positive ss.scale axis).le h₀ ht'
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hc) (fun _ _=>⟨Q,hm⟩)
  (fun _ _=>hu') (fun _ _=>hj.degree_base.symm)
 have h':=degree_base hp
 rw[deg,show dim (P.map (generic slots Ω))=0+1 from hdim] at h'
 apply count_cancel ss.scale
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
  h.trans_eq (congrArg (fun x:ℚ=>x*((C*C*G:ℕ):ℚ)) h')
end
end
end Iris71.Geo
end
end
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m R r D' W':ℕ}
variable{τ F:Type} [Field F][Algebra K F]
local notation "B" => MvPolynomial τ F
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{P Q:Ideal (MvPolynomial τ F)}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable{y z:MvPolynomial τ F}
variable{α' β':(τ →₀ ℕ)→ℕ}

/- AtlasAmplify71 -/
section
theorem amplify_num(h:R*D<r*(D'+1))(hq:r*(D+m)<q):
  (q*R/r+1)*D+m<q*(D'+1):=by
 apply Nat.lt_of_mul_lt_mul_left (a:=r)
 calc
  _=(r*(q*R/r))*D+r*(D+m):=by ring
  _<(q*R)*D+q:=Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) hq
  _=q*(R*D+1):=by ring
  _≤q*(r*(D'+1)):=Nat.mul_le_mul_left _ h
  _=_:=by ring
theorem amplify_choose(hp:1<p)(ha:R*D<r*(D'+1))(hb:R*W<r*(W'+1))
  (m:ℕ):∃n k:ℕ,(p^n-1)*R<k*r∧k*D+m<p^n*(D'+1)∧k*W+m<p^n*(W'+1):=by
 have hr:0<r:=Nat.pos_of_ne_zero fun h=>by rw[h,zero_mul] at ha;omega
 obtain⟨n,hn⟩:=pow_unbounded_of_one_lt (max (r*(D+m)) (r*(W+m))) hp
 refine⟨n,p^n*R/r+1,?_,amplify_num ha ((le_max_left _ _).trans_lt hn),
  amplify_num hb ((le_max_right _ _).trans_lt hn)⟩
 apply lt_of_le_of_lt (Nat.mul_le_mul_right R (Nat.sub_le _ _))
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
theorem wt_unit_mul(hz:IsUnit g)(α:(σ →₀ ℕ)→ℕ)(f:A):wt α (f*g)≤wt α f:=by
 obtain⟨c,_,rfl⟩:=MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hz
 apply Finset.sup_le
 intro a ha
 rw[mem_support_iff,mul_comm,coeff_C_mul] at ha
 exact le_sup (f:=α) (mem_support_iff.mpr (right_ne_zero_of_mul ha))
theorem Restriction.clear_pow(hπ:Restriction π)(hq:0<q)(x:B):
  ∃a b:A,π a=x*(π b)^q∧IsUnit (π b):=by
 obtain⟨a,b,he,hu⟩:=hπ.2 x
 refine⟨a*b^(q-1),b,?_,hu⟩
 rw[map_mul,he,map_pow,mul_assoc,←pow_succ',Nat.sub_add_cancel hq]
variable[Fintype σ][IsAlgClosed K][Fact p.Prime][CharP K p]
variable{ι:Type} [Fintype ι][Fintype τ]
variable{e:(τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
theorem Solves.bound(hw:∀i,0<w i)(h:Solves δ w u)
  (hd:u.card=dim (RingHom.ker δ))
  (ha:∀a b,α' (a+b)=α' a+α' b)(hb:∀a b,β' (a+b)=β' a+β' b)
  {P:Ideal (MvPolynomial τ (Param K ι))}
  (hc:ChartAt (generic e K).toRingHom (branch δ w) P)
  (hl:(p^n-1)*∑i∈uᶜ,w i<t)
  (hf:covered α' β' D W (orderIdeal (generic e K).toRingHom (branch δ w) hc t) (π₀ (f^(p^n))))
  (hα:D<p^n*(D'+1))(hβ:W<p^n*(W'+1)):
  ∃z b:A,f*b-z∈RingHom.ker δ∧IsUnit (π₀ b) ∧
   wt α' (π₀ z)≤D'∧wt β' (π₀ z)≤W':=by
 obtain⟨x,hx,hu,hv⟩:=hf
 obtain⟨a,b,he,hh⟩:=(restricted e K).clear_pow (pow_pos (Fact.out:Nat.Prime p).pos n) x
 have ho:WOrd w (atImage δ) (original L ((f*b)^(p^n)-a)) t:=by
  apply order_back (restricted e K) hw hc
  rw[map_sub,mul_pow,map_mul,map_pow (generic e K) b,he,←sub_mul]
  exact Ideal.mul_mem_right _ _ hx
 have hd₁:=(wt_unit_mul (hh.pow (p^n)) α' x).trans hu
 have hd₂:=(wt_unit_mul (hh.pow (p^n)) β' x).trans hv
 rw[←he,wt_generic] at hd₁ hd₂
 have ke:∀d a,keep e (d+a)=keep e d+keep e a:=by intros;ext;simp
 obtain⟨z,hz,h₁,h₂⟩:=h.extract hw hd
  (α:=fun d=>α' (keep e d)) (β:=fun d=>β' (keep e d))
  (fun a b=>by rw[ke,ha]) (fun a b=>by rw[ke,hb]) ho hl
  (hd₁.trans_lt hα) (hd₂.trans_lt hβ)
 exact⟨z,b,hz,hh,by rwa[wt_generic],by rwa[wt_generic]⟩
end

/- AtlasCartier71 -/
section
variable[Fintype σ][IsAlgClosed K][Fact p.Prime][CharP K p]
variable{ι:Type} [Fintype ι][Fintype τ]
variable{e:(τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
variable{N:Net K σ}
omit [Fintype σ] [Fintype τ] [Fintype ι] [Fact p.Prime] [IsAlgClosed K] [CharP K p] in
theorem Restriction.covered(hπ:Restriction π)
  (h:∀f:A, ∃z b:A,f*b-z∈P.comap π∧IsUnit (π b) ∧
   wt α' (π z)≤D'∧wt β' (π z)≤W') (x:B):covered α' β' D' W' P x:=by
 obtain⟨f,b,he,hb⟩:=hπ.2 x
 obtain⟨z,c,hz,hc,h₁,h₂⟩:=h f
 obtain⟨a,ha⟩:∃a:B,(π b*π c)*a=1:=isUnit_iff_exists_inv.mp (hb.mul hc)
 have hu:IsUnit a:=isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans ha⟩
 refine⟨π z*a,?_,(wt_unit_mul hu _ _).trans h₁,(wt_unit_mul hu _ _).trans h₂⟩
 have hh:=P.mul_mem_right a (show π (f*c-z)∈P from hz)
 rw[map_sub,map_mul,he,sub_mul,mul_assoc x,mul_assoc x,ha,mul_one] at hh
 exact hh
theorem Net.cartier(N:Net K σ)(hv:N.Valid p)(ht:t≤N.T)
  (ha:∀a b,α' (a+b)=α' a+α' b)(hb:∀a b,β' (a+b)=β' a+β' b)
  (hs:∀f∈N.V t,wt α' (π₀ f)≤D∧wt β' (π₀ f)≤W)
  {P:Ideal (MvPolynomial τ (Param K ι))}(hp:P.IsPrime)(h₀:dim P=0)
  (he:RingHom.ker δ=P.comap π₀)
  (h:Solves δ N.w u)(hd:u.card=dim (RingHom.ker δ))
  (hi:∀M:Ideal A,M.IsPrime→M<RingHom.ker δ→t≤N.top M)
  (hα:(∑i∈uᶜ,N.w i)*D<(t-N.top (RingHom.ker δ))*(D'+1))
  (hβ:(∑i∈uᶜ,N.w i)*W<(t-N.top (RingHom.ker δ))*(W'+1))
  (x:MvPolynomial τ F₀):covered α' β' D' W' P x:=by
 let:CharP L p:=charP_of_injective_algebraMap (algebraMap K L).injective p
 have hπ:=restricted e K
 have hc:=hπ.chart N.bound hp he
 have hh:=N.pinned hπ (P:=P) (t:=t) (by rwa[←he])
 obtain⟨m,hm⟩:=lift_pin ha hb (D:=D) (W:=W) (by rintro _ ⟨f,hf,rfl⟩;exact hs f hf) hp h₀ hh
 obtain⟨n,k,hk,hu,hw⟩:=amplify_choose (Fact.out:Nat.Prime p).one_lt hα hβ m
 let l:=k*(t-N.top (RingHom.ker δ))
 have hl:=sup_le (order_power hc (N.order_image hc hv ht) k) (order_depth hc l)
 apply hπ.covered _ x
 rw[←he]
 intro f
 apply h.bound N.bound hd ha hb hc hk _ hu hw
 obtain⟨z,hz,h₁,h₂⟩:=hm k l (π₀ (f^(p^n)))
 exact⟨z,hl hz,h₁,h₂⟩
end
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:Decoders}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}

/- AtlasCartFrame71 -/
section
abbrev Jet3:=MvPolynomial (Fin 3) (Generic 2)
abbrev cartEval(f:R →ₐ[Ω] E):=aeval (R:=Generic 2)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.jet_map(hf:Fibre2 J f)(x:R):cartEval f (generic slots Ω x)=f x:=by
 have he:((cartEval f).restrictScalars Ω).comp (generic slots Ω)=f:=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.restrictScalars_apply]
  obtain⟨i,rfl⟩:=slots.surjective i
  cases i with
  | inl i=>
   rw[generic_left,cartEval,MvPolynomial.aeval_X]
   fin_cases i<;>rfl
  | inr i=>
   change cartEval f (generic slots Ω (seedPoly slots Ω i))=f (seedPoly slots Ω i)
   rw[generic_right,AlgHom.commutes,hf.seed]
 exact DFunLike.congr_fun he x
theorem Fibre2.frame_span(hf:Fibre2 J f)
  (hc:∀x:Jet3,covered (jetF threeSlots) (idxF threeSlots) d w
    (J.map (generic slots Ω)) x):
  Submodule.span (Generic 2) (f '' (frame d w:Set R))= ⊤ := by
 let U:=Submodule.span (Generic 2) (f '' (frame d w:Set R))
 have hl:liftSystem (Generic 2) (generic slots Ω) (frame d w) ≤
   U.comap (cartEval f).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  change cartEval f (generic slots Ω y)∈U
  rw[hf.jet_map]
  exact Submodule.subset_span ⟨y,hy,rfl⟩
 rw[frame,alignBoth.box_eq] at hl
 refine top_unique (fun y _=> ?_)
 obtain⟨x,rfl⟩:=hf.full y
 obtain⟨z,hz,h₁,h₂⟩:=hc x
 have hk:cartEval f x=cartEval f z:=by
  rw[Height.generic_kernel slots hf.vanish hf.jet_map,RingHom.mem_ker,map_sub,sub_eq_zero] at hz
  exact hz
 change cartEval f x∈U
 rw[hk]
 exact hl ((box_mem threeSlots).mpr ⟨h₁,h₂,fun i=>Fin.elim0 i⟩)
theorem cart_prune{σ K L:Type} [Field K][Field L][Algebra K L]
  [Fintype σ] [dec:DecidableEq σ]{δ:MvPolynomial σ K →ₐ[K] L}{u:Finset σ}{w:σ→ℕ}
  {i:σ}{f:MvPolynomial σ K}(S:Solves δ w u)(hw:∀j,0<w j)
  (hf:f∈RingHom.ker δ)(h₁:MvPolynomial.pderiv i f∉RingHom.ker δ)
  (h₂:∀j∉u,MvPolynomial.pderiv j f=0):Solves δ w (u.erase i):=by
 have he:dec=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact S.remove hw hf h₁ h₂
theorem Surface.normal_cost(hJ:Surface J)(q:Weigh N G C):
  letI:=hJ.prime
  ∃u,Solves (geomPoint J) N.w u∧u.card=dim (RingHom.ker (geomPoint J)) ∧
   ∑i∈uᶜ,N.w i≤G+2*C:=by
 let:=hJ.prime
 have hc:jetPlaces.card=3:=by simp[jetPlaces]
 have hd:dim (RingHom.ker (geomPoint J))=2:=by rw[ker_geomPoint,hJ.size]
 obtain⟨f,hf,i,hi,h₁,h₂⟩:=next_coord p7000 (RingHom.ker_isPrime (geomPoint J)) jetPlaces
  (by rw[hd,hc];decide)
 refine⟨_,cart_prune (q.solves hJ.prime hJ.light) N.bound hf h₁ h₂,?_,?_⟩
 · rw[hd,card_erase_of_mem hi,hc]
 have hs:(jetPlaces.erase i)ᶜ=insert i ({3,4}:Finset (Fin 5)):=by
  ext k
  simp[jetPlaces]
  grind
 rw[hs,sum_insert (by simp[jetPlaces] at hi;simp;grind),sum_pair (by decide),q.first,q.second]
 have:=q.high i
 omega
end

/- AtlasCartReading71 -/
section
variable{D:ℚ}
theorem cart_floors{r B:ℕ}(hB:0<B)(hD:1≤D)
  (hc:(B:ℚ)*88024≤(r:ℚ)*D):
  ∃d w:ℕ,1≤d∧(d:ℚ)≤D∧88024*(w:ℚ)≤28896*D ∧
  B*88021<r*(d+1)∧B*28892<r*(w+1):=by
 have hr:0<(r:ℚ):=by
  by_contra! hn
  have:0<(B:ℚ):=by exact_mod_cast hB
  linarith only[hc,this,mul_nonpos_of_nonpos_of_nonneg hn (by linarith:0≤D)]
 refine⟨⌊D⌋₊,⌊28896*D/88024⌋₊,Nat.le_floor (by simpa using hD),
  Nat.floor_le (by linarith),?_,?_,?_⟩
 · have h:=Nat.floor_le (show 0≤28896*D/88024 by linarith)
   linarith only[h]
 · have h:=mul_lt_mul_of_pos_left (Nat.lt_floor_add_one D) hr
   have hu:(B:ℚ)*88021<(r:ℚ)*(⌊D⌋₊+1:ℚ):=by linarith only[h,hc,Nat.cast_nonneg (α:=ℚ) B]
   exact_mod_cast hu
 · have h:=mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (28896*D/88024)) hr
   have hu:(B:ℚ)*28892<(r:ℚ)*(⌊28896*D/88024⌋₊+1:ℚ):=by
    linarith only[h,hc,Nat.cast_nonneg (α:=ℚ) B]
   exact_mod_cast hu
theorem Surface.represent(hJ:Surface J)(q:Weigh N G C)(ht:j≤N.T)
  (hs:N.V j≤boxSpace slots Ω 88021 28892 limits)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hα:(G+2*C)*88021<(j-N.top J)*(d+1))
  (hβ:(G+2*C)*28892<(j-N.top J)*(w+1)):
  ∀x:Jet3,covered (jetF threeSlots) (idxF threeSlots) d w (J.map (generic slots Ω)) x:=by
 let:=hJ.prime
 obtain⟨u,hu,hd,hc⟩:=hJ.normal_cost q
 have de:(instDecidableEqFin 5)=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[de] at hc
 obtain⟨hp,he⟩:=generic_prime slots hJ.prime (independent_slots hJ.seeds)
 have h₀:=Height.generic_zero slots hJ.prime (independent_slots hJ.seeds) (by simp[hJ.size])
 have hδ:RingHom.ker (geomPoint J)=(J.map (generic slots Ω)).comap (generic slots Ω):=by
  rw[ker_geomPoint,he]
 refine N.cartier q.valid ht (jetF_add threeSlots) (idxF_add threeSlots) (D:=88021) (W:=28892)
  ?_ hp h₀ hδ hu hd ?_ ?_ ?_
 · intro f hf
   have hz:=(box_mem threeSlots).mp (alignBoth.box_le hs (change_mem (Generic 2) (generic slots Ω) hf))
   exact⟨hz.1,hz.2.1⟩
 · rwa[ker_geomPoint]
 · rw[ker_geomPoint]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hα
 · rw[ker_geomPoint]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem Surface.reading(hJ:Surface J)(q:Weigh N G C)(ht:j≤N.T)
  (hs:N.V j≤boxSpace slots Ω 88021 28892 limits)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hD:1≤D)(hc:((G+2*C:ℕ):ℚ)*88024≤((j-N.top J:ℕ):ℚ)*D):
  Reading J D:=by
 have hB:0<G+2*C:=by have:=q.pos;omega
 obtain⟨d,w,h₁,hd,hw,hα,hβ⟩:=cart_floors hB hD hc
 exact⟨fun _ _ _ _ _ _ _ hf=>
  ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.represent q ht hs hi hα hβ)⟩⟩
end
end Iris71.Geo
end
end
end
noncomputable section
namespace Koala73.Inlet7101
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable{K σ ι:Type*} [Field K]{e d k n m:ℕ}{T:Finset ι}{v c:ι→K}
variable{a:σ→K}{p:ι→MvPolynomial σ K}
variable{B:MvPolynomial σ K}{G:ℕ→MvPolynomial σ K}{w:σ→ℕ}
set_option maxHeartbeats 1500000
section
def twist(k:ℕ)(v:ι→K)(p:ι→MvPolynomial σ K):=fun x=>C (v x^k)*p x
theorem shifted(i j:Fin e):
  raw e T v (twist k v p) i j =
  raw (e+k) T v p ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩:=by
 simp only[raw,of_apply,twist,pow_add,map_mul,mul_assoc]
def lo(e k i:ℕ):=row (e-k) (i-k)
def hi(e k j:ℕ):=col (e-k) j
def mat(d e k:ℕ)(T:Finset ι)(v c:ι→K)(B:MvPolynomial σ K)
  (G:ℕ→MvPolynomial σ K):=
 Matrix.of fun i j:Fin e=>entry d T v c B G i.val (j.val+k) (lo e k i.val+hi e k j.val)
theorem span(hk:k≤e):
  (∑i:Fin e,lo e k i.val) + ∑j:Fin e,hi e k j.val=spanCost (e-k):=by
 unfold spanCost
 rw[Fin.sum_univ_eq_sum_range (lo e k),Fin.sum_univ_eq_sum_range (hi e k),
  Fin.sum_univ_eq_sum_range (row (e-k)),Fin.sum_univ_eq_sum_range (col (e-k))]
 congr 1
 · conv_lhs=>arg 1;rw[show e=k+(e-k) by omega]
   rw[sum_range_add,sum_eq_zero (fun i hi=>by have:=mem_range.mp hi;unfold lo Window.row;omega),zero_add]
   exact sum_congr rfl fun i _=>by simp[lo]
 conv_lhs=>arg 1;rw[show e=e-k+k by omega]
 rw[sum_range_add,sum_eq_zero (s:=range k) (fun j _=>by unfold hi Window.col;omega),add_zero]
 rfl
theorem scale(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card):
  (B^d)^e*(mat d e k T v c B G).det =
   B^(spanCost (e-k))*(raw e T v (twist k v (tests d v c B G))).det:=by
 let L:=raw e T v (twist k v (tests d v c B G))
 let M:=Matrix.of fun i j:Fin e=>B^(lo e k i.val)*L i j
 have hy:(B^d)•mat d e k T v c B G =
   Matrix.of fun i j:Fin e=>B^(hi e k j.val)*M i j:=by
  ext i j
  simp only[mat,M,L,Matrix.smul_apply,smul_eq_mul,of_apply,shifted]
  rw[entry_scale (e:=e+k) hv hn ht ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ _
   (by dsimp[lo,hi,Window.row,Window.col];omega),pow_add]
  ring
 apply_fun Matrix.det at hy
 rw[←span hk,pow_add]
 simp only[M,L,prod_pow_eq_pow_sum,Matrix.det_smul,Fintype.card_fin,
  Matrix.det_mul_row,Matrix.det_mul_column, ←mul_assoc] at hy
 rw[mul_comm (B ^ ∑i:Fin e,lo e k i.val)]
 exact hy
theorem local_order(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card)(hb:eval a B≠0)
  (he:(T.filter (fun x=>eval a (tests d v c B G x)≠0)).card+m≤e):
  (mat d e k T v c B G).det∈thick a m:=by
 have hh:eval a ((B^d)^e)≠0:=by
  rw[map_pow,map_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hb)
 apply Window.cancel hh
 rw[scale hv hn hk ht]
 apply Ideal.mul_mem_left
 apply raw_order
 refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) he
 intro x hx
 obtain⟨h,hx⟩:=mem_filter.mp hx
 exact mem_filter.mpr ⟨h,fun hz=>hx (by rw[twist,map_mul,hz,mul_zero])⟩
end

/- InletPrice71 -/
section
theorem price(hk:k≤e)(hB:WeightCap w n B)
  (hG:∀l≤d,WeightCap w (m+l*n) (G l)):
  WeightCap w (e*m+spanCost (e-k)*n) (mat d e k T v c B G).det:=by
 rw[det_apply']
 refine WeightCap.sum fun π _↦ ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=K))]
 refine WeightCap.scal ?_ _
 let r:Fin e→ℕ:=fun j↦lo e k (π j).val
 let u:Fin e→ℕ:=fun j↦hi e k j.val
 have he: ∑j:Fin e,(m+(r j+u j)*n)=e*m+spanCost (e-k)*n:=by
  rw[←span hk];unfold r u
  rw[sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←sum_mul,
   sum_add_distrib,Equiv.sum_comp π (fun j:Fin e↦lo e k j.val)]
 rw[←he]
 exact WeightCap.prod fun i _↦entry_cost hB hG _ _ _
end
end Koala73.Inlet7101
end
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Koala73.Geometry.Lough
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Window Inlet7101
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem missing_test{T:Finset ι}{x:σ→k}{e:ℕ}
  (hv:Function.Injective v)(hn:∀i∈T,v i≠0)
  (ht:e+450+d≤T.card)(hb:eval x B≠0)
  (H:Finset ι)(he:∀i∈T,eval x (tests d v r B G i)=0↔i∈H):
  (mat d e (min e 450) T v r B G).det∈thick x (e-(T \ H).card) ∧
  ((T \ H).card=e→eval x (mat d e (min e 450) T v r B G).det≠0):=by
 have he':T.filter (fun i=>eval x (tests d v r B G i)≠0)=T \ H:=by
  ext i
  rw[mem_filter,Finset.mem_sdiff]
  exact and_congr_right fun hi=>not_congr (he i hi)
 constructor
 · by_cases heq:(T \ H).card≤e
   · apply local_order hv hn (min_le_left ..) (by omega) hb
     rw[he']
     omega
   · rw[Nat.sub_eq_zero_of_le (by omega)]
     exact in_thick.mpr fun _ h=>by omega
 · intro heq
   have hs:=congrArg (eval x)
    (Inlet7101.scale (e:=e) (k:=min e 450) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
   rw[map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
   intro h
   rw[h,mul_zero] at hs
   refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
   rw[←heq,←he']
   congr 1
   exact filter_congr fun i hi=>by simp[twist,pow_ne_zero _ (hn i hi)]
theorem test_weight(v r:ι→k)(hv:Function.Injective v)
  (hn:∀i∈S,v i≠0)(hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests d v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤d,WeightCap w (m+l*n) (G l))
  {T:Finset ι}(ht:T⊆S)
  {e : ℕ} (hsize : e+450+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
  ∃g:R,g∉P∧WeightCap w (e*m+spanCost (e-min e 450)*n) g ∧
   ∀y∈c,g∈thick (j y) (e-(T \ A y).card):=by
 have hi (y : «Z») (hy : y ∈ c) :=
  missing_test hv (fun i h=>hn i (ht h)) hsize (hb y hy)
   (A y) (v:=v) (r:=r) (G:=G) (fun i h=>he y hy i (ht h))
 exact⟨_,fun hh=>(hi z hz).2 hmiss (hon _ hh z hz),Inlet7101.price (min_le_left ..) hc hg,fun y hy=>(hi y hy).1⟩
end Koala73.Geometry.Lough
end
end

/- QuoinMix71 -/
section
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit(p:ℚ):=
 if p≤μ then ρ*(p-μ) else if p≤Λ then ρ*(p-μ)/(1-p) else p-μ
def debit(p:ℚ):=η₀*max (p-Λ) 0
def loss(p:ℚ):=max (μ-p) 0
theorem average{p:ℚ}(hl:0≤p)(hp:p≤1):
  ρ*(p-μ)≤(1-p)*credit p+p*debit p:=by
 unfold credit debit
 split_ifs with h h'
 · rw[max_eq_right (by linarith:p-Λ≤0)]
   nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
 · rw[max_eq_right (by linarith:p-Λ≤0),mul_div_cancel₀ _ (by linarith:1-p≠0)]
   linarith
 · rw[max_eq_left (by linarith:0≤p-Λ)]
   nlinarith [mul_nonneg (by linarith:0≤p-Λ) (by linarith:0≤η₀*p-(p-μ))]
theorem credit_low{p:ℚ}(h:p≤μ):credit p= -ρ*loss p:=by
 rw[credit,ite_eq_left h,loss,max_eq_left (by linarith:0≤μ-p)]
 ring
theorem credit_bound(p:ℚ):credit p≤p-μ+Λ*loss p:=by
 by_cases h:p≤μ
 · rw[credit_low h,loss,max_eq_left (by linarith:0≤μ-p)]
   linarith
 rw[loss,max_eq_right (by linarith:μ-p≤0),mul_zero,add_zero,credit,ite_eq_right h]
 split_ifs with h'
 · rw[div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤p-μ) (by linarith:0≤Λ-p)]
 · exact le_rfl
theorem credit_l{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:p≤t):
  (1-t)*credit p≤ρ*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have hn:=mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤1-t)
    (by linarith:ρ*(p-μ)≤0)
   linarith
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   linarith
 · linarith
theorem credit_r{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:t≤p):
  (1-t)*credit p≤α₀*(p-μ)-(Λ-μ)*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have:p=μ:=by linarith
   have:t=μ:=by linarith
   subst p t
   norm_num
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤Λ-p) (by linarith:0≤p-t)]
 · nlinarith [mul_nonneg (by linarith:0≤t-μ) (by linarith:0≤p-Λ)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{x r y l u a c v t:ℚ}
theorem test_bound(hx:0≤x)(hx':x≤80/1000)
  (hl:0≤l)(hl':l≤156/1000)
  (h:μ-x-l-(μ-y-((γ₀+x)*μ+r)-(Λ*l+u))≤κ₀*(μ-x-l-450/N₀)^2+ε₀):
  r+u<404/1000*x-y+2*κ₀*l*x:=by
 linarith only[h,hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low(hx:0≤x)(ha:0≤a)(ha':a≤156/1000)
  (hv:(136954/262144)*v≤(γ₀+x)*(a-v))(hc:c≤r+v-ρ*a):
  c≤r+203/1000*x:=by
 have hp:0<α₀+x:=by linarith
 apply(mul_le_mul_iff_right₀ hp).mp
 linarith only[hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
  mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small(hx:0≤x)(hy:0≤y)
  (hr:r<404/1000*x-y)(ht:(γ₀+x)*(t-μ)≤r):t≤Λ:=by
 by_contra! hn
 linarith only[hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
  (by linarith:0≤γ₀+x)]
theorem extra_high(hx:0≤x)(hx':x≤80/1000)(hy:0≤y)
  (hr:r<404/1000*x-y)(hm:μ≤t)(ht:(γ₀+x)*(t-μ)≤r)
  (hc:(1-t)*c≤α₀*r+((136954/262144)*ρ-(Λ-μ)*(γ₀+x))*(t-μ)):
  c≤r+203/1000*x:=by
 have h:t≤Λ:=threshold_small hx hy hr ht
 have hs:0<γ₀+x:=by linarith
 have h0:0≤r:=le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
 have h1:0≤(136954/262144)*ρ-(Λ-μ)*(γ₀+x):=by linarith
 have h2:(γ₀+x)*(1-t)*c≤ρ*(α₀+x)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
 have h3:ρ*(α₀+x)≤3/2*((γ₀+x)*(1-t)):=by linarith only[hx,hy,hr,ht]
 have h4:c≤3/2*r:=by
  apply(mul_le_mul_iff_right₀ (mul_pos hs (by linarith:0<1-t))).mp
  linarith only[h2,mul_le_mul_of_nonneg_right h3 h0]
 linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def frac(s:Finset ι):ℚ:=s.card/N₀
def part(s:Finset ι)(f:ι→ℚ):ℚ:=(∑i∈s,f i)/N₀
theorem frac_nonneg(s:Finset ι):0≤frac s:=by unfold frac;positivity
theorem frac_sdiff(h:s⊆b):frac (b \ s)=frac b-frac s:=by
 unfold frac
 rw[card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff(h:s⊆b)(f:ι→ℚ):part (b \ s) f=part b f-part s f:=by
 unfold part
 rw[sum_sdiff_eq_sub h,sub_div]
theorem part_const(s:Finset ι)(q:ℚ):part s (fun _=>q)=frac s*q:=by
 unfold part frac
 rw[sum_const,nsmul_eq_mul]
 ring
theorem part_add(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i+g i)=part s f+part s g:=by
 unfold part
 rw[sum_add_distrib,add_div]
theorem part_sub(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i-g i)=part s f-part s g:=by
 unfold part
 rw[sum_sub_distrib,sub_div]
theorem part_mul(s:Finset ι)(q:ℚ)(f:ι→ℚ):
  part s (fun i=>q*f i)=q*part s f:=by
 unfold part
 rw[←mul_sum,mul_div_assoc]
theorem part_mono(h:∀i∈s,f i≤g i):part s f≤part s g:=
 div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset(h:s⊆b)(hf:∀i∈b,0≤f i):part s f≤part b f:=
 div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _=>hf i hi) (by norm_num)
theorem part_pos(h:∀i∈s,0≤f i):0≤part s f:=
 div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr(h:∀i∈s,f i=g i):part s f=part s g:=by
 unfold part
 rw[sum_congr rfl h]
theorem pick_bottom(p:ι→ℚ){k:ℕ}(hk:0<k)(h:k≤b.card):
  ∃s⊆b,s.card=k∧ ∃t:ℚ,(∀i∈s,p i≤t)∧(∀i∈b \ s,t≤p i):=by
 obtain⟨s,hs,hmin⟩:=exists_min_image (b.powersetCard k) (fun r=> ∑i∈r,p i)
  (powersetCard_nonempty.mpr h)
 obtain⟨hs,hk'⟩:=mem_powersetCard.mp hs
 obtain⟨j,hj,hmax⟩:=exists_max_image s p (card_pos.mp (by omega))
 refine⟨s,hs,hk',p j,hmax,fun i hi=> ?_⟩
 obtain⟨hib,his⟩:=mem_sdiff.mp hi
 have hi':i∉s.erase j:=fun ht=>his (mem_of_mem_erase ht)
 have ht:insert i (s.erase j)∈b.powersetCard k:=by
  apply mem_powersetCard.mpr
  refine⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
  rw[card_insert_of_notMem hi',card_erase_of_mem hj]
  omega
 specialize hmin _ ht
 rw[sum_insert hi'] at hmin
 linarith [sum_erase_add s p hj]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem pick_top(h:frac b≤229/1000)(hf:∀i∈b,0≤f i):
  ∃s⊆b,frac s≤156/1000∧η₀*part b f≤part s f:=by
 by_cases hb:b.card=0
 · rw[card_eq_zero.mp hb] at *
   exact⟨∅,Subset.rfl,by norm_num[frac],by simp[part]⟩
 let k:=(681*b.card+999)/1000
 have hk:0<k:=by unfold k;omega
 obtain⟨s,hs,hc,t,hs',ho'⟩:=pick_bottom (fun i=> -f i) hk (b:=b) (by unfold k;omega)
 have hs1:681*b.card≤1000*s.card:=by unfold k at hc;omega
 have hs2:1000*s.card≤681*b.card+999:=by unfold k at hc;omega
 have hs3:681*(b.card:ℚ)≤1000*s.card:=by exact_mod_cast hs1
 have hs4:1000*(s.card:ℚ)≤681*b.card+999:=by exact_mod_cast hs2
 have hq:η₀*frac b≤frac s:=by unfold frac;linarith
 refine⟨s,hs,by unfold frac at *;linarith,?_⟩
 let r:=max (-t) 0
 have h1:part s (fun _=>r)≤part s f:=part_mono fun i hi=>
  max_le (by linarith [hs' i hi]) (hf i (hs hi))
 have h2:part (b \ s) f≤part (b \ s) (fun _=>r):=part_mono fun i hi=>
  le_max_of_le_left (by linarith [ho' i hi])
 rw[part_const] at h1
 rw[part_const,part_sdiff hs,frac_sdiff hs] at h2
 linarith only[h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _:0≤r)]
def hot(p:ι→ℚ)(b:Finset ι):=b.filter fun i=>Λ<p i
theorem remove_hot(h:frac (hot p b)≤229/1000):
  ∃s⊆b,frac s≤156/1000∧Λ*frac s+part b (fun i=>debit (p i))≤part s p:=by
 let f (i:ι):=p i-Λ
 have hh:∀i∈hot p b,0≤f i:=
  fun i hi=>sub_nonneg.mpr (mem_filter.mp hi).2.le
 obtain⟨s,hs,hs',hf⟩:=pick_top h hh
 refine⟨s,hs.trans (filter_subset _ _),hs',?_⟩
 have he:part (hot p b) f=part b (fun i=>max (p i-Λ) 0):=by
  unfold part hot f
  rw[sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs with h'
  · exact(max_eq_left (by linarith:0≤p i-Λ)).symm
  · exact(max_eq_right (by linarith:p i-Λ≤0)).symm
 rw[he] at hf
 unfold f at hf
 rw[part_sub,part_const] at hf
 unfold debit
 rw[part_mul]
 linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
variable{x r y t:ℚ}
 (hs:s⊆b)(hc:frac s=(136954/262144))(ho:frac (b \ s)=γ₀+x)
 (hr:part (b \ s) (fun i=>p i-μ)=r)
 (hl:∀i∈s,p i≤t)(hh:∀i∈b \ s,t≤p i)
 (hx:0≤x)(hx':x≤80/1000)(hy:0≤y)(hr':r<404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit(ht:t≤μ)(ha:part b (fun i=>loss (p i))≤156/1000):
  part b (fun i=>credit (p i))≤r+203/1000*x:=by
 let L i:=loss (p i)
 let C i:=credit (p i)
 have h1:part s (fun _=>μ-t)≤part s L:=
  part_mono fun i hi=>le_max_of_le_left (by linarith [hl i hi])
 have h2:part (b \ s) L≤part (b \ s) (fun _=>μ-t):=
  part_mono fun i hi=>max_le (by linarith [hh i hi]) (by linarith)
 rw[part_const,hc] at h1
 rw[part_const,ho] at h2
 have he:part s C=part s (fun i=> -ρ*L i):=
  part_congr fun i hi=>credit_low ((hl i hi).trans ht)
 rw[part_mul] at he
 have hg:part (b \ s) C≤part (b \ s) (fun i=>p i-μ+Λ*L i):=
  part_mono fun i _=>credit_bound _
 rw[part_add,hr,part_mul,part_sdiff hs C] at hg
 apply extra_low (a:=part b L) (v:=part (b \ s) L) hx
  (part_pos fun _ _=>le_max_right _ _) ha
 · linarith only[part_sdiff hs L,h2,mul_le_mul_of_nonneg_left h1
    (by linarith:0≤γ₀+x),congrArg (fun q=>(γ₀+x)*q) (part_sdiff hs L)]
 · change part b C≤_
   linarith only[he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit(ht:μ≤t):
  part b (fun i=>credit (p i))≤r+203/1000*x:=by
 have hm:part (b \ s) (fun _=>t-μ)≤part (b \ s) (fun i=>p i-μ):=
  part_mono fun i hi=>sub_le_sub (hh i hi) le_rfl
 rw[part_const,ho,hr] at hm
 have h:=threshold_small hx hy hr' hm
 have h1:part s (fun i=>(1-t)*credit (p i))≤part s (fun _=>ρ*(t-μ)):=
  part_mono fun i hi=>credit_l ht h (hl i hi)
 have h2:part (b \ s) (fun i=>(1-t)*credit (p i)) ≤
   part (b \ s) (fun i=>α₀*(p i-μ)-(Λ-μ)*(t-μ)):=
  part_mono fun i hi=>credit_r ht h (hh i hi)
 rw[part_mul,part_const,hc] at h1
 rw[part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
 apply extra_high hx hx' hy hr' ht hm
 linarith only[h1,h2]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def Pass(w b:Finset ι)(p:ι→ℚ):Prop:=
 ∀s⊆b,s.card=136954→ ∀m⊆w \ b,
  frac m-(part s p+part m p)≤κ₀*(frac m-450/N₀)^2+ε₀
def score(w b:Finset ι)(p:ι→ℚ):=
 part b (fun i=>credit (p i))+part (w \ b) (fun i=>debit (p i))
theorem label_bound(hw:w.card=262144)(hb:b⊆w)
  (hmin:178363≤b.card)(hmax:b.card≤199324)
  (ha:part w (fun i=>loss (p i))≤156/1000)
  (hh:frac (hot p w)≤229/1000)
  (hy:part w p≤μ)(htest:Pass w b p):
  score w b p<Λ*(μ-frac (w \ b))-(μ-part w p):=by
 obtain⟨s,hs,hs',t,hl,hh'⟩:=pick_bottom p (b:=b)
  (by norm_num:0<136954) (by omega)
 let x:=μ-frac (w \ b)
 let y:=μ-part w p
 let r:=part (b \ s) (fun i=>p i-μ)
 have hw':frac w=1:=by norm_num[frac,hw]
 have hc:frac s=(136954/262144):=by norm_num[frac,hs']
 have hx:0≤x:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(178363:ℚ)≤b.card by exact_mod_cast hmin]
 have hx':x≤80/1000:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(b.card:ℚ)≤199324 by exact_mod_cast hmax]
 have ho:frac (b \ s)=γ₀+x:=by
  unfold x
  rw[frac_sdiff hb,hw',frac_sdiff hs,hc]
  ring
 have hr:part (b \ s) p=(γ₀+x)*μ+r:=by
  unfold r
  rw[part_sub,part_const,ho]
  ring
 have he (d:Finset ι) (hd:d⊆w \ b) (hd':frac d≤156/1000)
   (u:ℚ)(hu:Λ*frac d+u≤part d p):
   r+u<404/1000*x-y+2*κ₀*frac d*x:=by
  have hm:=htest s hs hs' _ (sdiff_subset (t:=d))
  rw[frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
  rw[part_sdiff hs] at hr
  apply test_bound hx hx' (frac_nonneg _) hd'
  rw[show μ-x=frac (w \ b) by unfold x;ring,show μ-y=part w p by unfold y;ring]
  linarith only[hm,hr,hu]
 have hr':r<404/1000*x-y:=by
  have hr0:=he ∅ (empty_subset _) (by norm_num[frac]) 0 (by simp[part,frac])
  simpa[frac] using hr0
 have hc':part b (fun i=>credit (p i))≤r+203/1000*x:=by
  rcases le_total t μ with ht|ht
  · exact low_hit hs hc ho (r:=r) rfl hl hh' hx ht
     ((part_subset hb (fun _ _=>le_max_right _ _)).trans ha)
  · exact high_hit hs hc ho (r:=r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
 have hhot:frac (hot p (w \ b))≤229/1000:=by
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
 obtain⟨d,hd,hd',hu⟩:=remove_hot hhot
 have hr2:=he d hd hd' _ hu
 change part b _+part (w \ b) _<Λ*x-y
 linarith only[hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem second(hw:w.card=262144)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2))
  (a:ℚ):
  part w (fun i=>(p i-a)^2)≤(2-2*a)*part w p+a^2-47888/100000:=by
 have h:=part_congr (s:=w) (f:=fun i=>(p i-a)^2)
  (g:=fun i=>(2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _=>by ring)
 rw[h,part_sub,part_add,part_mul,part_const,show frac w=1 by norm_num[frac,hw]]
 linarith
theorem moments(hw:w.card=262144)(hy:part w p≤μ)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2)):
  part w (fun i=>loss (p i))≤156/1000∧frac (hot p w)≤229/1000:=by
 constructor
 · have h:part w (fun i=>(8/10)*loss (p i))≤part w (fun i=>(p i-(μ+1/5))^2):=by
    apply part_mono
    intro i _
    unfold loss
    rcases le_total 0 (μ-p i) with hi|hi
    · rw[max_eq_left hi]
      linarith only[sq_nonneg (p i-μ+1/5)]
    · rw[max_eq_right hi,mul_zero]
      exact sq_nonneg _
   rw[part_mul] at h
   linarith only[hy,h,second hw h2 (μ+1/5)]
 · have h:part (hot p w) (fun _=>(Λ-21/100)^2)≤part w (fun i=>(p i-21/100)^2):=by
    apply le_trans _ (part_subset (filter_subset (fun i=>Λ<p i) w) (fun _ _=>sq_nonneg _))
    apply part_mono
    intro i hi
    exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
   rw[part_const] at h
   linarith only[hy,h,second hw h2 (21/100)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
 wt : «Z» → ℚ
 nonneg:∀z∈c,0≤wt z
 atom:∀z∈c,wt z≤1/2000
 mass: ∑z∈c,wt z=1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const(a:ℚ):d.expect (fun _=>a)=a:=by
 rw[expect,←sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
 simp only[expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
 simp only[expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
 rw[expect,expect,mul_sum]
 apply sum_congr rfl
 intro i _
 ring
theorem mono(h:∀z∈c,f z≤g z):d.expect f≤d.expect g:=
 sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict(h:∀z∈c,f z<g z):d.expect f<d.expect g:=by
 have he:∃z∈c,0<d.wt z:=by
  by_contra! hn
  have:(∑z∈c,d.wt z)≤0:=sum_nonpos hn
  linarith [d.mass]
 obtain⟨z,hz,hp⟩:=he
 exact sum_lt_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
  ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
  d.expect (fun z=>part s (F z))=part s (fun i=>d.expect (fun z=>F z i)):=by
 unfold part expect
 simp only[div_eq_mul_inv,←mul_assoc,mul_sum]
 rw[←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss(i:ι):=d.expect (fun z=>if i∈b z then 0 else 1)
theorem domain(i:ι):0≤d.miss b i∧d.miss b i≤1:=by
 unfold miss
 constructor
 · conv_lhs=>rw[←d.const 0]
   apply d.mono
   intro z _
   split<;>simp
 · conv_rhs=>rw[←d.const 1]
   apply d.mono
   intro z _
   split<;>simp
theorem missing(s:Finset ι)(f:ι→ℚ):
  d.expect (fun z=>part (s \ b z) f)=part s (fun i=>d.miss b i*f i):=by
 let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
 have he (z : «Z») : part (s \ b z) f = part s (F z) := by
  have he':s \ b z=s.filter (fun i=>i∉b z):=by ext;simp
  unfold part F
  rw[he',sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h:i∈b z<;>simp[h]
 simp_rw [he]
 rw[d.exchange]
 apply part_congr
 intro i _
 unfold F miss
 rw[d.mul,mul_comm]
theorem count(s:Finset ι):
  d.expect (fun z=>frac (s \ b z))=part s (d.miss b):=by
 simpa only[part_const,mul_one] using d.missing b s (fun _=>1)
theorem hitting(s:Finset ι)(h:∀z∈c,b z⊆s)(f:ι→ℚ):
  d.expect (fun z=>part (b z) f)=part s (fun i=>(1-d.miss b i)*f i):=by
 have he:d.expect (fun z=>part (b z) f) =
   d.expect (fun z=>part s f-part (s \ b z) f):=by
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw[part_sdiff (h i hi)]
  ring
 rw[he,d.sub,d.const,d.missing,←part_sub]
 apply part_congr
 intro i _
 ring
end Law
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
 size:w.card=262144
 contained:∀z∈c,b z⊆w
 many:∀z∈c,178363≤(b z).card
 few:∀z∈c,(b z).card≤199324
 pair:∀z∈c, ∀y∈c,y≠z→(b z ∩ b y).card≤136504
namespace Codes
variable(h:Codes c w b)(d:Law c)
include h
theorem mean:part w (d.miss b)≤μ:=by
 rw[←d.count,←d.const μ]
 apply d.mono
 intro z hz
 unfold frac
 rw[card_sdiff_of_subset (h.contained z hz),h.size]
 have hc:(262144-(b z).card:ℕ)≤83781:=by have:=h.many z hz;omega
 linarith [show(((262144-(b z).card:ℕ):ℚ))≤83781 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
  47888/100000≤frac (w \ b z)+part (b z) (d.miss b):=by
 classical
 have h0:d.expect (fun y=>(125640/262144)-(if y=z then (125640/262144) else 0)) ≤
   d.expect (fun y=>frac (w \ b z)+frac (b z \ b y)):=by
  apply d.mono
  intro y hy
  split_ifs with e
  · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
  · have hm:=card_sdiff_add_card_inter (b z) (b y)
    have hi:=h.pair z hz y hy e
    have ht:=h.contained z hz
    have he:125640≤(w \ b z).card+(b z \ b y).card:=by
     rw[card_sdiff_of_subset ht,h.size]
     omega
    have he':(125640:ℚ)≤((w \ b z).card:ℚ)+(b z \ b y).card:=by exact_mod_cast he
    unfold frac
    linarith
 have he:d.expect (fun y=>if y=z then (125640/262144) else 0)=d.wt z*((125640/262144)):=by
  simp[Law.expect,mul_ite,hz]
 rw[d.sub,d.const,he,d.add,d.const,d.count] at h0
 linarith [d.atom z hz]
theorem union_bound:47888/100000≤part w (fun i=>2*d.miss b i-(d.miss b i)^2):=by
 have he:d.expect (fun _=>47888/100000) ≤
   d.expect (fun z=>frac (w \ b z)+part (b z) (d.miss b)):=
  d.mono fun _ hz=>h.row d hz
 rw[d.const,d.add,d.count,d.hitting b w h.contained,←part_add] at he
 apply he.trans
 apply part_mono
 intro i _
 exact le_of_eq (by ring)
end Codes
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible(h:Codes c w b)(d:Law c)(test:∀z∈c,Pass w (b z) (d.miss b)):False:=by
 obtain⟨ha,hh⟩:=moments h.size (h.mean d) (h.union_bound d)
 have he:d.expect (fun z=>score w (b z) (d.miss b)) <
   d.expect (fun z=>Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))):=
  d.strict fun z hz=>label_bound h.size (h.contained z hz) (h.many z hz)
   (h.few z hz) ha hh (h.mean d) (test z hz)
 unfold score at he
 rw[d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
  d.count,←part_add] at he
 have hl:part w (fun i=>ρ*(d.miss b i-μ)) ≤
   part w (fun i=>(1-d.miss b i)*credit (d.miss b i)+d.miss b i*debit (d.miss b i)):=
  part_mono fun i _=>average (d.domain b i).1 (d.domain b i).2
 rw[part_mul,part_sub,part_const,show frac w=1 by norm_num[frac,h.size]] at hl
 linarith only[he,hl]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force(h:Codes c w b)(d:Law c)
  (he:∀z∈c, ∀T⊆w, ∀e:ℕ,e+136954≤T.card→(T \ b z).card=e →
   d.expect (fun y=>((e-(T \ b y).card:ℕ):ℚ))/N₀≤κ₀*((e:ℚ)/N₀-450/N₀)^2+ε₀):
  False:=by
 apply impossible h d
 intro z hz s hs hc m hm
 have hd:Disjoint s m:=disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp (hm hj)).2 (hs hi)
 have ht:s ∪ m⊆w:=union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
 have hm':(s ∪ m) \ b z=m:=by
  ext i
  rw[mem_sdiff,mem_union]
  constructor
  · rintro ⟨hi|hi,hh⟩
    · exact(hh (hs hi)).elim
    · exact hi
  · intro hi
    exact⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
 refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw[card_union_of_disjoint hd,hc];omega)
  (by rw[hm']))
 have hu:=d.mono (f:=fun y=>(m.card:ℚ)-((s ∪ m) \ b y).card)
  (g:=fun y=>((m.card-((s ∪ m) \ b y).card:ℕ):ℚ)) (by
   intro y _
   by_cases hi:((s ∪ m) \ b y).card≤ m.card
   · rw[Nat.cast_sub hi]
   · exact(sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
 rw[d.sub,d.const] at hu
 apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
 have he':=d.count b (s ∪ m)
 unfold frac at he'
 simp only[div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
 have hpart:part (s ∪ m) (d.miss b)=part s (d.miss b)+part m (d.miss b):=by
  unfold part
  rw[sum_union hd,add_div]
 rw[sub_div,←hpart,←he']
 unfold frac
 exact le_of_eq (by ring)
end Koala73.Quoin71
end
end

/- QuoinForce71 -/
section
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin71
namespace Weights
variable(W:Weights c j w P L)
def law_quoin71(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total):Law c where
 wt z:=W.m z/W.total
 nonneg z hz:=div_nonneg (W.pos z hz) hp.le
 atom z hz:=(div_le_iff₀ hp).mpr (by linarith [ha z hz])
 mass:=by
  simp only[div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_quoin71(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total)
  {g:R}{n:ℕ}(hg:g∉P)(hc:WeightCap w n g)
  (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
  (W.law_quoin71 hp ha).expect (fun z=>(t z:ℚ))*W.total≤n+1:=by
 rw[Law.expect,sum_mul]
 refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
 apply sum_congr rfl
 intro z _
 change W.m z/W.total*(t z:ℚ)*W.total=_
 field_simp
theorem fit_quoin71{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83781)(ht:262433*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+Window.spanCost (q-min q 450)*n)+1):
  u/262144≤49945/100000*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+Window.spanCost (q-min q 450)*n)≤4*(83781*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
 have hh':4*((q:ℚ)*m+Window.spanCost (q-min q 450)*(n:ℚ)) ≤
   4*(83781*(10*(a:ℚ)))+ ((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)*(2*a):=by exact_mod_cast hh
 have lower:((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)≤((q:ℚ)-450)^2:=by
  rcases le_total q 450 with h|h
  · rw[min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
    exact sq_nonneg _
  · rw[min_eq_right h,Nat.cast_sub h,pow_two]
    norm_num
 have lm:=mul_le_mul_of_nonneg_right lower (by positivity:(0:ℚ)≤2*a)
 push_cast at he
 apply(mul_le_mul_iff_right₀ (show 0<(a:ℚ) by positivity)).mp
 linarith only[ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
  mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sq_nonneg ((q:ℚ)-450))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.contradiction_quoin71(W:Weights c j w P 262144)(h:Codes c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:262433*(a:ℚ)≤W.total)(ha':∀z∈c,2000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests 136504 v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤136504,WeightCap w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.law_quoin71 hp ha'
 apply Quoin71.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83781:=by
  have hsmall:T \ A z⊆S \ A z:=by
   intro x hx
   exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound:=card_le_card hsmall
  rw[he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
  have hmany:=h.many z hz
  omega
 let t (y : «Z») := e - (T \ A y).card
 have hd:0≤D.expect (fun y=>(t y:ℚ)):=
  sum_nonneg fun i hi=>mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
 exact fit_quoin71 ha hm hn hq htot hd (W.expect_cut_quoin71 hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end
end

/- QuoinScreen71 -/
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem pair_bound71(hg:Packet r g t a)(hd:a≤136504)
  {y:K}(hz:z∈t)(hy:y∈t)(hne:y≠z):
  (marks r (g z) ∩ marks r (g y)).card≤136504:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71(hg:Packet r g t a)(hd:a≤136504):
  ∃y:K, ∀z∈t,z≠y→(marks r (g z)).card≤199324:=by
 by_cases h:∃y∈t,199324<(marks r (g y)).card
 · obtain⟨y,hy,hμ⟩:=h
   refine⟨y,fun z hz hne=> ?_⟩
   have hp:=pair_bound71 hg hd hy hz hne
   have hs:=card_le_univ (marks r (g y) ∪ marks r (g z))
   rw[IRSProfile.card_index] at hs
   have ht:=card_union_add_card_inter (marks r (g y)) (marks r (g z))
   omega
 push Not at h
 exact⟨0,fun z hz _=>h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
abbrev Slots71:=Option (Fin (136504+1))
def width71(m n:ℕ):Slots71→ℕ
 | none=>n
 | some l=>m+l.val*n
def slot71(l:ℕ):Slots71:=some ⟨min l 136504,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71(m n:ℕ)(l:ℕ):width71 m n (slot71 l)≤ m+l*n:=by
 simp only[slot71,width71]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
end Koala73.Slices.Orbit.QuoinScreen71
end
end
end
end
section
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasClock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
def start:ℚ:=val 250000
def middle:ℚ:=val 820000
def stopAt:ℚ:=val 5310000
structure Schedule(p:Parameters) (c:Phase) (E:ℚ):Prop where
 minimum:val 12238600≤val p.mass
 first:val 5698460≤val p.gap
 high:E≤Dual.E₁
 price:c.L≤72936
 frame:Dual.Frame c E
 cap:∀{x:ℚ} {rows:Layers (val p.mass)},Pressure rows start (val p.gap) Dual.gap x→x≤(8477/200)
theorem Survey.bottom (ss : Survey N G C E p tab) : val p.mass ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem low_dim(hp:P.IsPrime)(hn:P≠ ⊥):dim P≤4:=by
 have ht:=dim_strict (inferInstance:(⊥ : Ideal R).IsPrime) (bot_lt_iff_ne_bot.mpr hn) hp.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at ht
 omega
theorem under_top(hp:P.IsPrime)(hd:dim P≤4):
  ∃j,j≤N.T∧(∀J:Ideal R,J.IsPrime→J<P→j≤N.top J) ∧
  ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=by
 have hb: ⊥ < P:=bot_lt_iff_ne_bot.mpr (by
  intro he;rw[he,dim_zero_ideal,Fintype.card_fin] at hd;omega)
 have hs:∃j, ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=
  ⟨_,⊥,inferInstance,hb,rfl⟩
 obtain⟨J,hj,hj',he⟩:=Nat.find_spec hs
 exact⟨Nat.find hs,he.trans_le (N.top_le _),fun M hm hl=>Nat.find_min' hs ⟨M,hm,hl,rfl⟩,
  J,hj,hj',he⟩
theorem Survey.deep(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hu:P.IsPrime)(hj:P<J):τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ((Dual.val_le.mpr (by decide:5310000≤12238600)).trans (sd.minimum.trans ss.bottom))
 have h₀:=low_dim hu hb
 have h₁:=dim_strict hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤ start+(τ-start)) (hl.2.2.1 P hu hj he)
 apply le_trans _ (hl.2.1 P hu hj he)
 exact hm.trans (le_trans (show stopAt≤ start+val 5698460 by
  norm_num[stopAt,start,Dual.val,Dual.unit,Certificate.rat]) (add_le_add_right sd.first _))
theorem Survey.reading(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle<τ):Reading J (cartDegree E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.deep sd hp hl hm hM hlt
 have hb:τ-start≤((j-N.top J:ℕ):ℚ)/unitC C:=
  division_gap ss.scale.fac ha (show age N C J≤ start from hl.1)
 have hu:0<τ-start:=sub_pos.mpr (lt_trans (show start< middle by norm_num[start,middle,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤cartDegree E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:stopAt<1:=by norm_num[stopAt,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤ start:=Dual.val_nn _
  linarith only[hm,hh,hz,ss.scale.large]
 apply hp.reading ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,Atlas71.Physical.factor]
  ring
 rw[heq,cartDegree,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.large
 change (E+2)*unitC C*(τ-start)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end Iris71.Geo
end

/- IrisCurveGrid -/
section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{D E:Type} [Field D][Field E][Algebra D E]
variable{d w:ℕ}{F:D[X][Y]}
def columns(α β:E)(d w:ℕ)(i: ↥(shape d w)):E:=α^i.val.2*β^i.val.1
theorem eval_columns(α β:E)(c: ↥(shape d w)→D):
  evalGrid D α β d w c= ∑j,c j•columns α β d w j:=by
 change aevalAeval α β (∑j,monomial j.val.1 (monomial j.val.2 (c j)))=_
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
 simp[columns,Algebra.smul_def,mul_assoc]
theorem span_columns(D:Type)[Field D][Algebra D E](α β:E)(d w:ℕ):
  span D (Set.range (columns α β d w))=(evalGrid D α β d w).range:=by
 classical
 apply le_antisymm
 · apply span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact⟨Pi.single i 1,by rw[eval_columns];simp[Pi.single_apply]⟩
 · rintro _ ⟨c,rfl⟩
   rw[eval_columns]
   exact Submodule.sum_mem _ (fun i _=>smul_mem _ _ (subset_span (Set.mem_range_self _)))
theorem Grid.has_coeff(h:Iris71.Rect.Grid F d w)(hF:F≠0):
  ∃i,sample d w 0 0 F i≠0:=by
 by_contra! ht
 exact hF (h.read_zero (funext ht))
theorem Grid.relation(h:Iris71.Rect.Grid F d w)(α β:E):
  ∑j,sample d w 0 0 F j•columns α β d w j=aevalAeval α β F:=by
 rw[←eval_columns]
 exact congrArg (aevalAeval α β) h.rebuild
end Iris71.Rect
end
namespace Iris71.Height

/- IrisCurveRows -/
section
open Module Submodule Polynomial
variable{D E L ι:Type} [Field D][Field E][Field L][Fintype ι]
variable[Algebra D E][Algebra D L][Module.Finite D E][Algebra.IsSeparable D E]
variable{v:ι→E}
theorem span_rows(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L](hv:LinearIndependent D v):
  span L (Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i)))= ⊤ := by
 classical
 have ht:span L (Set.range (AlgHom.toLinearMap:(E →ₐ[D] L)→E →ₗ[D] L))= ⊤ := by
  apply(linearIndependent_algHom_toLinearMap D E L).span_eq_top_of_card_eq_finrank'
  rw[Module.finrank_linearMap_self,AlgHom.card_of_splits D E L (fun x=>IsNormalClosure.splits x)]
 let p:(E →ₗ[D] L) →ₗ[L] (ι→ L):=
  { toFun:=fun f i=>f (v i)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
 have hs:Function.Surjective p:=by
  intro w
  let b:=Basis.span hv
  obtain⟨g,hg⟩:=(b.constr D w).exists_extend
  refine⟨g,?_⟩
  funext i
  have hh:=DFunLike.congr_fun hg (b i)
  rw[Basis.constr_basis,LinearMap.comp_apply] at hh
  change g (v i)=w i
  simpa only[Submodule.subtype_apply,b,Basis.coe_span_apply] using hh
 have hmap:=congrArg (Submodule.map p) ht
 rw[Submodule.map_span,←Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at hmap
 exact hmap
theorem conjugate_rows(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L][DecidableEq ι](hv:LinearIndependent D v):
  ∃f:ι→E →ₐ[D] L,(Matrix.of fun i j=>f i (v j)).det≠0:=by
 classical
 let U:=Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i))
 have hU:finrank L (span L U)=Fintype.card ι:=by
  rw[show span L U= ⊤ from span_rows L hv,finrank_top,Module.finrank_pi]
 obtain⟨u,hu,_,hi⟩:=exists_fun_fin_finrank_span_eq L U
 choose f hf using hu
 let e:=Fintype.equivFinOfCardEq hU.symm
 refine⟨f ∘ e,?_⟩
 apply IsUnit.ne_zero
 rw[←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_row_iff_isUnit]
 have he:(Matrix.of fun i j=>(f ∘ e) i (v j)).row=u ∘ e:=
  funext fun i=>hf (e i)
 rw[he]
 exact hi.comp e e.injective
theorem with_normal(D E:Type)[Field D][Field E][Algebra D E][Module.Finite D E]
  {Q:Prop}(h:∀(L:Type)[Field L][Algebra D L][Module.Finite D L]
    [IsNormalClosure D E L],Q):Q:=by
 let L:=AlgebraicClosure D
 let:Nonempty (E →ₐ[D] L):=⟨IsAlgClosed.lift⟩
 exact h (IntermediateField.normalClosure D E L)
end

/- IrisCurveMinors -/
section
open Module Submodule Matrix
variable{k D E L ι:Type} [Field k][Field D][Field E][Field L]
variable[Fintype ι][DecidableEq ι][Algebra k E][Algebra k L]
variable[Algebra D E][Algebra D L]
variable{v:ι→E}{c:ι→D}{i:ι}
theorem delete_independent(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1):
  LinearIndependent D (fun j:{j // j≠i}=>v j.val):=by
 rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_eq_zero_iff_eq_neg] at hz
 let W:=span D (Set.range (fun j:{j // j≠i}=>v j.val))
 have hm:∀j,v j∈W:=by
  intro j
  by_cases hj:j=i
  · subst j
    rw[←inv_smul_smul₀ hi (v i),hz]
    exact W.smul_mem _ (W.neg_mem (W.sum_mem fun l _=>W.smul_mem _
     (subset_span (Set.mem_range_self l))))
  exact subset_span ⟨⟨j,hj⟩,rfl⟩
 have he:W=span D (Set.range v):=by
  refine le_antisymm (span_mono ?_) (span_le.mpr fun _ ⟨j,h⟩=>h ▸ hm j)
  rintro _ ⟨j,rfl⟩
  exact⟨j.val,rfl⟩
 apply linearIndependent_iff_card_eq_finrank_span.mpr
 change Fintype.card {j // j≠i}=finrank D W
 rw[he,hr]
 exact(Fintype.card_subtype_compl (fun j=>j=i)).trans
  (congrArg _ (Fintype.card_subtype_eq i))
theorem cramer_mem{W:ι→ Submodule k L}{M:Matrix ι ι L}{u y:ι→ L}
  (hm:∀i j,M i j∈W i)(hy:∀i,y i∈W i)(hu:M *ᵥ u=y)(j:ι):
  M.det*u j∈ ∏i,W i:=by
 have hh:M.cramer y=M.det•u:=by
  rw[←hu,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
 change (M.det•u) j∈_
 rw[←hh,cramer_apply]
 apply det_mem
 intro i l
 by_cases hl:l=j
 · rw[hl,updateCol_self];exact hy i
 · rw[updateCol_ne hl];exact hm i l
variable[Algebra k D][IsScalarTower k D E][IsScalarTower k D L]
variable[Module.Finite D E][Module.Finite D L][Algebra.IsSeparable D E][IsNormalClosure D E L]
variable{A:Submodule k E}{d:ℕ}
theorem Growth.minors(L:Type)[Field L][Algebra k L][Algebra D L][IsScalarTower k D L]
  [Module.Finite D L][IsNormalClosure D E L]
  (g:Growth A d)(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(B:Submodule k L) (t:L),t≠0 ∧
   Growth B ((Fintype.card ι-1)*(d*(finrank D L/finrank D E))) ∧
   ∀j,t*algebraMap D L (c j)∈B:=by
 obtain⟨f,hf⟩:=conjugate_rows L (delete_independent hi hz hr)
 let M:=Matrix.of (fun u (j:{j // j≠i})=>f u (v j.val))
 let W:=fun u=>A.map ((f u).restrictScalars k).toLinearMap
 let y:=fun u=> -f u (v i)
 let e:=algebraMap D L (c i)
 have he:e≠0:=(map_ne_zero _).mpr hi
 have hw (u:{j // j≠i}) (j:ι):f u (v j)∈W u:=⟨_,hv j,rfl⟩
 have hm (u j:{j // j≠i}):M u j∈W u:=hw u _
 have hu:Fintype.card {j // j≠i}=Fintype.card ι-1:=
  (Fintype.card_subtype_compl (fun j=>j=i)).trans
   (congrArg _ (Fintype.card_subtype_eq i))
 refine⟨∏u,W u,M.det*e⁻¹,mul_ne_zero hf (inv_ne_zero he),?_,?_⟩
 · rw[←hu];exact g.conjugate_product f
 intro j
 by_cases hj:j=i
 · rw[hj,mul_assoc,show algebraMap D L (c i)=e from rfl,inv_mul_cancel₀ he,mul_one]
   exact det_mem hm
 let z:=fun j:{j // j≠i}=>e⁻¹*algebraMap D L (c j.val)
 have hz':M *ᵥ z=y:=by
  rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_comm,add_eq_zero_iff_eq_neg] at hz
  funext u
  have hh:=DFunLike.congr_arg (f u) hz
  rw[map_sum,map_neg,map_smul,Algebra.smul_def] at hh
  simp only[Algebra.smul_def,map_mul,AlgHom.commutes] at hh
  rw[mulVec,dotProduct]
  calc
   _=e⁻¹*∑l:{j // j≠i},algebraMap D L (c l.val)*f u (v l.val):=by
    rw[Finset.mul_sum];exact Finset.sum_congr rfl fun l _=>
     show f u (v l.val)*(e⁻¹*algebraMap D L (c l.val))=_ by ring
   _=y u:=by unfold e;rw[hh,mul_neg,inv_mul_cancel_left₀ he]
 rw[mul_assoc]
 exact cramer_mem hm (fun u=>(W u).neg_mem (hw _ _)) hz' ⟨j,hj⟩
end
section
open Module Submodule Polynomial Iris71.Descent

/- IrisCurveEstimate -/
section
variable{k D L ι:Type} [Field k][Field D][Field L][Fintype ι]
variable[Algebra k D][Algebra k L][Algebra D L][IsScalarTower k D L]
variable[Module.Finite D L]{x:D}{a:L}{A:Submodule k L}{d e:ℕ}{P:ι→k[X]}
theorem slope_bound(C n m:ℕ)(h:∀u:ℕ,(u+1)*n≤u*m+C):n≤ m:=by
 by_contra! hn
 have hh:=h (C+1)
 rw[Nat.succ_mul (C+1)] at hh
 have hm:=Nat.mul_le_mul_left (C+1) hn
 rw[Nat.mul_succ] at hm
 omega
theorem Growth.lower(g:Growth A e)(hx:Transcendental k x)
  (h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hb:∀j,(P j).natDegree≤d)(ha:a≠0)
  (hm:∀j,a*aeval (algebraMap D L x) (P j)∈A):
  d*finrank D L≤e:=by
 by_cases hp:d=0
 · simp[hp]
 let s:=algebraMap D L x
 let b:=Module.finBasis D L
 let V:=span k (Set.range b)
 have hv:V.FG:=fg_span (Set.finite_range b)
 have hh:Free k s V (finrank D L):=free_basis hx b.linearIndependent
  (fun i=>subset_span (Set.mem_range_self _))
 have hw:=(seg_fg k s d).mul hv
 obtain⟨C,hC⟩:=g.bound _ hw
 apply slope_bound C
 intro m
 let q:=(m+1)*d
 obtain⟨v,hv',hv₀⟩:=hh q
 have hl:span k (Set.range v)≤V*seg k s q:=span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hv₀ i
 have hm':span k {a^m}*(V*seg k s q)≤A^m*(seg k s d*V):=by
  rw[mul_comm V,←mul_assoc,←mul_assoc]
  exact mul_le.mpr fun _ hy _ hz=>
   mul_mem_mul (tuple_span h i hd (Nat.pos_of_ne_zero hp) hb hm m hy) hz
 let:=Module.Finite.iff_fg.mpr (hv.mul (seg_fg k s q))
 let:=Module.Finite.iff_fg.mpr ((g.finite.pow m).mul hw)
 have hu:=(finrank_mono hm').trans (hC m)
 rw[translate_rank (pow_ne_zero m ha)] at hu
 have hs:=(finrank_mono hl).trans hu
 rw[finrank_span_eq_card hv',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
 rw[←Nat.mul_assoc,Nat.mul_comm _ (finrank D L)]
 exact hs
end

/- IrisCurveDelta -/
section
variable{k D E ι:Type} [Field k][Field D][Field E][Fintype ι]
variable[Algebra k D][Algebra k E][Algebra D E][IsScalarTower k D E]
variable[Module.Finite D E][Algebra.IsSeparable D E]
variable{x:D}{d:ℕ}{A:Submodule k E}{c:ι→D}{v:ι→E}{i:ι}
theorem clear_ratio{δ m n d r:ℕ}(hp:0< m)(h:δ*m≤r*(d*(m/n))):
  δ*n≤r*d:=by
 apply Nat.le_of_mul_le_mul_right _ hp
 calc
  _=δ*m*n:=by ring
  _≤r*(d*(m/n))*n:=Nat.mul_le_mul_right _ h
  _=r*d*(m/n*n):=by ring
  _≤r*d*m:=Nat.mul_le_mul_left _ (Nat.div_mul_le_self m n)
theorem Growth.delta(g:Growth A d)(hx:Transcendental k x)(hf:Fractions k D x)
  (hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(a:D) (Q:ι→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*c j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(Fintype.card ι-1)*d:=by
 classical
 obtain⟨a,Q,ha,hp,hQ⟩:=primitive_tuple hx hf hi
 obtain⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ (fun j=>(Q j).natDegree)
  ⟨i,Finset.mem_univ _⟩
 have hb (l:ι):(Q l).natDegree≤(Q j).natDegree:=hj l (Finset.mem_univ _)
 refine⟨a,Q,_,ha,hQ,hb,?_⟩
 apply with_normal D E
 intro L _ _ _ _
 let:Algebra k L:=((algebraMap D L).comp (algebraMap k D)).toAlgebra
 let:IsScalarTower k D L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 obtain⟨B,t,ht,g',hB⟩:=g.minors L hi hz hr hv
 apply clear_ratio (m:=finrank D L) finrank_pos
 apply g'.lower hx hp j rfl hb (a:=t*(algebraMap D L a)⁻¹)
  (mul_ne_zero ht (inv_ne_zero ((map_ne_zero (algebraMap D L)).mpr ha)))
 intro l
 let e:=IsScalarTower.toAlgHom k D L
 change t*(e a)⁻¹*aeval (e x) (Q l)∈B
 rw[aeval_algHom_apply,hQ,map_mul,mul_assoc,inv_mul_cancel_left₀ ((map_ne_zero e).mpr ha)]
 exact hB l
end
end

/- IrisCurveSupport -/
section
open Module Submodule Polynomial Iris71.Descent Iris71.Rect
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra D E][Module.Finite D E]
theorem finite_separable{p:ℕ} [CharP D p](hp:finrank D E<p):Algebra.IsSeparable D E:=by
 constructor
 intro y
 have hi:=IsIntegral.of_finite D y
 apply(separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
 intro hz
 let f:=minpoly D y
 have hn:0<f.natDegree:=minpoly.natDegree_pos hi
 have h₀:=congrArg (fun g:D[X]=>g.coeff (f.natDegree-1)) hz
 change (derivative f).coeff _=(0:D[X]).coeff _ at h₀
 rw[coeff_derivative,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,←leadingCoeff,
  (show f.Monic from minpoly.monic hi),one_mul,coeff_zero] at h₀
 exact((minpoly.natDegree_le y).trans_lt hp).not_ge
  (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff D p _).mp h₀))
variable[Algebra k D][Algebra k E][IsScalarTower k D E]
variable{x:D}{d w m:ℕ}{A:Submodule k E}{α β:E}{F:D[X][Y]}
theorem Growth.equation[Algebra.IsSeparable D E]
  (g:Growth A m)(hx:Transcendental k x)(hf:Fractions k D x)
  (hF:F≠0)(hg:Iris71.Rect.Grid F d w)(hz:aevalAeval α β F=0)
  (hr:finrank D (evalGrid D α β d w).range=d*w+d+w)
  (hv:∀j,columns α β d w j∈A):
  ∃(a:D) (Q: ↥(shape d w)→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*sample d w 0 0 F j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(d*w+d+w)*m:=by
 obtain⟨i,hi⟩:=hg.has_coeff hF
 have h₁:Fintype.card ↥(shape d w)-1=d*w+d+w:=by
  rw[Fintype.card_coe,shape_card,show(w+1)*(d+1)=d*w+d+w+1 by ring,Nat.add_sub_cancel]
 rw[←span_columns,←h₁] at hr
 rw[←h₁]
 exact g.delta hx hf hi ((hg.relation α β).trans hz) hr hv
end
end Iris71.Height

/- IrisPair -/
section
namespace Iris71.Pair
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{α β:E}{x y:F}{e:F →ₐ[k] E}
theorem via(k:Type)[Field k][Algebra k E][Module.Finite k E](α β:E){Q:Prop}
  (h:∀(F:Type)[Field F][Algebra k F][Module.Finite k F](e:F →ₐ[k] E)(x y:F),
   e x=α→e y=β→ Algebra.adjoin k ({x,y}:Set F)= ⊤ → Q):Q:=by
 let F:=IntermediateField.adjoin k ({α,β}:Set E)
 let x:F:=⟨α,IntermediateField.subset_adjoin k _ (by simp)⟩
 let y:F:=⟨β,IntermediateField.subset_adjoin k _ (by simp)⟩
 let e:=F.val
 apply h F e x y rfl rfl
 apply top_unique
 intro z _
 have hz:e z∈Algebra.adjoin k ({α,β}:Set E):=by
  rw[←IntermediateField.adjoin_toSubalgebra]
  exact z.property
 have hmap:(Algebra.adjoin k ({x,y}:Set F)).map e=Algebra.adjoin k ({α,β}:Set E):=by
  rw[AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
  rfl
 rw[←hmap] at hz
 obtain⟨z',hz',he⟩:=hz
 exact(e.injective he) ▸ hz'
theorem eval_pair(e:F →ₐ[k] E)(x y:F)(p:k[X][Y]):
  e (aevalAeval x y p)=aevalAeval (e x) (e y) p:=by
 have hh:e.comp (aevalAeval x y)=aevalAeval (e x) (e y):=by
  ext<;>simp
 exact DFunLike.congr_fun hh p
theorem rect_spans(e:F →ₐ[k] E){a j:ℕ}(h:Rect.support k x y a j= ⊤):
  ∀z∈Algebra.adjoin k ({e x,e y}:Set E),z∈Rect.support k (e x) (e y) a j:=by
 have hle:Rect.support k x y a j≤(Rect.support k (e x) (e y) a j).comap e.toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨i,r,hi,hr,rfl⟩
  exact subset_span ⟨i,r,hi,hr,by simp⟩
 have ht:Algebra.adjoin k ({e x,e y}:Set E)≤e.range:=
  Algebra.adjoin_le (by simp[Set.insert_subset_iff,Set.singleton_subset_iff])
 intro z hz
 obtain⟨w,rfl⟩:=ht hz
 exact hle (show w∈Rect.support k x y a j by rw[h];trivial)
theorem seed_degree{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:P.natDegree=0):
  (minpoly k x).natDegree≤Rect.horizontal P:=by
 have he:=eq_C_of_natDegree_eq_zero hz
 have hn:P.coeff 0≠0:=by
  intro ha
  exact hp (he.trans (by rw[ha,map_zero]))
 have ht:aeval x (P.coeff 0)=0:=by
  rw[he] at h
  simpa using h
 exact(natDegree_le_of_dvd (minpoly.dvd _ _ ht) hn).trans (Rect.horizontal_coeff _ _)
theorem value_degree{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:Rect.horizontal P=0):
  (minpoly k y).natDegree≤P.natDegree:=by
 have h':aevalAeval y x (Bivariate.swap P)=0:=by
  rw[Bivariate.aevalAeval_swap,h]
 simpa[Rect.horizontal,Bivariate.swap_swap_apply] using seed_degree (by simpa using hp) h' hz
end Iris71.Pair
end
end
end

/- IrisGeoTest -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
structure Marked(J:Ideal R) (G:Decoders) (w:K) (Γ:Finset K):Prop where
 prime:J.IsPrime
 size:dim J=1
 seed:Nonconstant J 3
 value:Nonconstant J 0
 reverse:Nonconstant J 4
 small:lineN J<p7000
 samples:On G w J Γ
 input:∃t h,Packet G w t h∧980≤h∧h≤5433∧Γ⊆t
theorem Marked.nonnegative(h:Marked J G w Γ):
  0≤lineH J∧0≤lineR J:=by
 constructor
 · exact div_nonneg (mixed_nonneg (l:=[«Y»])
    (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
 · exact mixed_nonneg (l:=[T]) (by simpa[ProperList] using (show Good T from box_good ..)) h.size.le
section Pair
variable{D F:Type} [Field D][Field F][Algebra D E][Algebra D F]{x y:F}{b:ℕ}
theorem rectangle_span(e:F →ₐ[D] E)(h:Rect.support D x y b 1000= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1000 b):=by
 have hl:Rect.support D (e x) (e y) b 1000≤ space D ![e y,e x,0] (Rectangle 1000 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[Physical.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.rect_spans e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
theorem rectangle_span1158(e:F →ₐ[D] E)(h:Rect.support D x y b 1158= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1158 b):=by
 have hl:Rect.support D (e x) (e y) b 1158≤ space D ![e y,e x,0] (Rectangle 1158 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[Physical.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.rect_spans e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
end Pair
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Marked.scalar_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1001):
  (Γ.card:ℚ)≤8900*lineH J:=by
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 exact hf.scalar_price h.size.le h.value h.samples p hl hh hΓ h.small hs
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
theorem Marked.small_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hy:e y=f (MvPolynomial.X 0))(hs:finrank (Generic 1) F≤1000):
  (Γ.card:ℚ)≤8900*lineH J:=by
 apply h.scalar_price hf
 rw[←hy,minpoly.algHom_eq _ e.injective]
 exact(minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked.rect_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hs:Rect.support (Generic 1) x y (Rect.breadth 9 (finrank (Generic 1) F) 1000) 1000= ⊤):
  let b:=Rect.breadth 9 (finrank (Generic 1) F) 1000
  (Γ.card:ℚ)≤8900/1000*(b*lineR J+1000*lineH J):=by
 intro b
 obtain⟨h₀,h₁⟩:=h.nonnegative
 have hb:0≤(b:ℚ)*lineR J:=mul_nonneg (Nat.cast_nonneg _) h₁
 by_cases he:b=0
 · have hn:=Census.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
   change _≤((b:ℚ)+2)*_ at hn
   rw[he] at hn
   have hh:(finrank (Generic 1) F:ℚ)≤1000:=by norm_num at hn;linarith only[hn]
   linarith only[h.small_price hf hy (by exact_mod_cast hh),hb]
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have hh':=rectangle_span e hs
 rw[hx,hy] at hh'
 have hh'':=hf.rectangle_price h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
  (Nat.pos_of_ne_zero he) hh'
 linarith only[hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
end

/- IrisGeoDelta -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
theorem generic_char(n:ℕ):CharP (Generic n) p7000:=by
 let g:=(algebraMap Ω (Generic n)).comp (algebraMap BaseField Ω)
 constructor
 intro m
 rw[←CharP.cast_eq_zero_iff BaseField p7000 m,←map_eq_zero_iff g g.injective,map_natCast]
theorem rectangular_mem(f:R →ₐ[Ω] E)(w:K)(a j:ℕ)(i: ↥(shape a j)):
  columns (conjugate f w) (f (MvPolynomial.X 0)) a j i ∈
   (T^a*U^j).map f.toLinearMap:=by
 obtain⟨ha,hj⟩:=mem_shape.mp i.property
 rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
 apply mul_mem_mul
 · have ht:(1:E)∈T.map f.toLinearMap:=⟨_,(box_good ..).1,map_one f⟩
   exact Atlas71.pow_inc ht ha ((T.map f.toLinearMap).pow_mem_pow (conjugate_mem f w) _)
 · have hu:(1:E)∈U.map f.toLinearMap:=⟨_,(varied_good _).1,map_one f⟩
   exact Atlas71.pow_inc hu hj ((U.map f.toLinearMap).pow_mem_pow (value_mem f) _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.rect_growth(hf:Fibre J f)(hd:dim J≤1)(a j:ℕ):
  ∃m:ℕ,Growth ((T^a*U^j).map f.toLinearMap) m ∧
   (m:ℚ)≤a*lineR J+j*lineH J:=by
 let W:=T^a*U^j
 have ht:Good T:=box_good ..
 have hu:Good U:=varied_good _
 have hw:Good W:=(ht.pow a).mul (hu.pow j)
 have hh:mixed J [W]=((symbol J [W]).toNat:ℚ):=by
  have hh:=symbol_lower (l:=[W]) (I:=J) (by simpa[ProperList] using hw) hd
  unfold mixed
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
 refine⟨_,degree_growth hf.vanish hd hf.cover hw hh,?_⟩
 have hl:ProperList ([]:List System):=by simp[ProperList]
 rw[←hh,mixed_mul hl hd (ht.pow _) (hu.pow _),mixed_pow hl hd ht,mixed_pow hl hd hu]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (value_le hd) (Nat.cast_nonneg _))
theorem Marked.delta(h:Marked J G w Γ)(hf:Fibre J f)
  {P:Polynomial (Polynomial (Generic 1))}{a j:ℕ}(hP:P≠0)
  (hg:Iris71.Rect.Grid P a j)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  (hr:finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
   a*j+a+j):
  ∃(t:Generic 1) (Q: ↥(shape a j)→ Polynomial Ω) (δ:ℕ),t≠0 ∧
   (∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample a j 0 0 P i) ∧
   (∀i,(Q i).natDegree≤δ) ∧
   (δ:ℚ)*finrank (Generic 1) E≤((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J):=by
 let:CharP (Generic 1) p7000:=generic_char 1
 have hn:=h.small
 rw[hf.degree] at hn
 let:Algebra.IsSeparable (Generic 1) E:=finite_separable (p:=p7000) (by exact_mod_cast hn)
 have hfrac:Descent.Fractions Ω (Generic 1) (parameter (label w)):=by
  exact fractions (E:=Generic 1) (label w)
 obtain⟨m,hm,hm'⟩:=hf.rect_growth h.size.le a j
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=hm.equation (trans (label w)) hfrac hP hg hz hr
  (rectangular_mem f w a j)
 refine⟨t,Q,δ,ht,hQ,hb,?_⟩
 exact le_trans (by exact_mod_cast hh)
  (mul_le_mul_of_nonneg_left hm' (show 0≤(a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
end

/- IrisCurveGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra k D][Algebra k E]
variable{d w δ:ℕ}{F:D[X][Y]}{Q: ↥(shape d w)→k[X]}
theorem specialize_ne(h:Prime F)(hw:0<F.natDegree)(a:D):
  F.map (evalRingHom a)≠0:=by
 intro h₀
 have h₁:C (Polynomial.X-C a)∣F:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply dvd_iff_isRoot.mpr
  have hh:=congrArg (fun P:D[X]=>P.coeff j) h₀
  simpa only[IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
 have hn:=h.irreducible.dvd_iff.mp h₁
 rcases hn with hu|ha
 · exact not_isUnit_X_sub_C a (isUnit_C.mp hu)
 have hh:=natDegree_le_of_dvd ha.dvd (show C (Polynomial.X-C a)≠0 by exact fun h=>X_sub_C_ne_zero a (C_eq_zero.mp h))
 rw[natDegree_C] at hh
 exact hw.not_ge hh
def specialize(p:ℕ)(Q: ↥(shape d w)→k[X]):k[X][Y]:=
 ∑i,monomial i.val.1 (Q i*(Polynomial.X^p)^i.val.2)
theorem specialize_grid(p:ℕ)(hb:∀i,(Q i).natDegree≤δ):
  Grid (specialize p Q) (p*d+δ) w:=by
 apply Grid.of_coeff
 intro i j hij
 unfold specialize
 rw[finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 rintro ⟨⟨b,a⟩,h⟩ _
 obtain⟨ha,hb'⟩:=mem_shape.mp h
 by_cases hj:j=b
 · subst b
   rw[coeff_monomial_same]
   apply coeff_eq_zero_of_natDegree_lt
   apply natDegree_mul_le.trans_lt
   rw[←pow_mul,natDegree_X_pow]
   have h₀:=hb ⟨⟨j,a⟩,h⟩
   have h₁:=Nat.mul_le_mul_left p ha
   change (Q ⟨⟨j,a⟩,h⟩).natDegree+p*a< i
   omega
 rw[coeff_monomial_of_ne _ hj,coeff_zero]
theorem specialize_ne_zero(p:ℕ){a x:D}(hg:Iris71.Rect.Grid F d w)(hF:Prime F)
  (hw:0<F.natDegree)(ha:a≠0)(hQ:∀j,aeval x (Q j)=a*sample d w 0 0 F j):
  specialize p Q≠0:=by
 have he:(specialize p Q).map (aeval x).toRingHom =
   C a*F.map (evalRingHom (x^p)):=by
  conv_rhs=>rw[←hg.rebuild]
  unfold specialize
  change _=C a*(∑j: ↥(shape d w),
   monomial j.val.1 (monomial j.val.2 (sample d w 0 0 F j))).map _
  rw[Polynomial.map_sum,Polynomial.map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[map_monomial,map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
   map_mul,hQ,map_pow,map_pow,aeval_X,coe_evalRingHom,eval_monomial,C_mul_monomial,mul_assoc]
 intro hz
 rw[hz,Polynomial.map_zero] at he
 exact mul_ne_zero (by simpa using ha) (specialize_ne hF hw _) he.symm
theorem specialize_eval(p:ℕ)(Q: ↥(shape d w)→k[X])(s y:E):
  aevalAeval s y (specialize p Q) =
   ∑i,aeval s (Q i)*((s^p)^i.val.2*y^i.val.1):=by
 unfold specialize
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial]
 simp[mul_assoc]
end Iris71.Rect
end
end

/- IrisGeoGraph -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
open Rect MvPolynomial
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable{d u:ℕ}
def genericLaw(w:K)(Q: ↥(shape d u)→ Polynomial Ω):R:=
 ∑i,Polynomial.aeval (MvPolynomial.X 3+C (label w)) (Q i) *
  ((MvPolynomial.X 4+C (label (σ w)))^i.val.2*MvPolynomial.X 0^i.val.1)
theorem mappedLaw(f:R →ₐ[Ω] E)(w:K)(Q: ↥(shape d u)→ Polynomial Ω):
  f (genericLaw w Q) =
   ∑i,Polynomial.aeval (f (MvPolynomial.X 3)+algebraMap Ω E (label w)) (Q i) *
    columns (conjugate f w) (f (MvPolynomial.X 0)) d u i:=by
 rw[genericLaw,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[map_mul,map_mul,map_pow,map_pow,map_add,←Polynomial.aeval_algHom_apply,map_add]
 simp only[columns,conjugate,show ∀c,f (C c)=algebraMap Ω E c from fun _=>f.commutes _]
theorem sampleLaw(w z:K)(Q: ↥(shape d u)→ Polynomial Ω)(G:Decoders):
  aeval (point G w z) (genericLaw w Q) =
   Polynomial.aevalAeval (label z) (point G w z 0) (specialize p7000 Q):=by
 rw[mappedLaw,specialize_eval]
 have hh:label (σ z)=label z^p7000:=map_pow label z p7000
 simp only[aeval_X,columns,conjugate,third,fourth,Algebra.algebraMap_self_apply,
  sub_add_cancel,hh]
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.member(hf:Fibre J f)(P:Polynomial (Polynomial (Generic 1)))
  (hg:Iris71.Rect.Grid P d u)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  {t:Generic 1}{Q: ↥(shape d u)→ Polynomial Ω}
  (hQ:∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample d u 0 0 P i):
  genericLaw w Q∈J:=by
 let e:=IsScalarTower.toAlgHom Ω (Generic 1) E
 have hx:f (MvPolynomial.X 3)+algebraMap Ω E (label w)=e (parameter (label w)):=by
  rw[hf.seed]
  exact(src_eq (label w)).symm
 rw[hf.vanish,mappedLaw,hx]
 have hh:=hg.relation (conjugate f w) (f (MvPolynomial.X 0))
 rw[hz] at hh
 conv_rhs=>rw[←smul_zero t,←hh,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[Polynomial.aeval_algHom_apply,hQ,←mul_smul,Algebra.smul_def]
 rfl
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect

/- IrisCurveTransfer -/
section
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k L E:Type} [Field k][Field L][Field E][Algebra k E]
variable{d w:ℕ}{F:E[X][Y]}
theorem Grid.transfer(e:k ≃+* L)(h:Iris71.Rect.Grid F d w)(hF:F≠0):
  ∃c: ↥(shape d w)→ L,(∃i,c i≠0) ∧
   ∀s y:k,aevalAeval (algebraMap k E s) (algebraMap k E y) F=0 →
    ∑j,c j*((e s)^j.val.2*(e y)^j.val.1)=0:=by
 obtain⟨i,hi⟩:=h.has_coeff hF
 obtain⟨f,hf⟩:=Module.Projective.exists_dual_ne_zero k hi
 refine⟨fun j=>e (f (sample d w 0 0 F j)),⟨i,(_root_.map_ne_zero _).mpr hf⟩,?_⟩
 intro s y hz
 have he: ∑j,(s^j.val.2*y^j.val.1)•sample d w 0 0 F j=0:=by
  rw[←hz,←h.relation]
  apply Finset.sum_congr rfl
  intro j _
  rw[Algebra.smul_def,map_mul,map_pow,map_pow,columns,smul_eq_mul,mul_comm]
 have hh:=DFunLike.congr_arg e (DFunLike.congr_arg f he)
 simp only[map_sum,map_smul,smul_eq_mul,map_mul,map_pow,map_zero] at hh
 rw[←hh]
 exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
theorem linear_eval{c: ↥(shape d 1)→ L}(s y:L):
  y*((build d 1 c).coeff 1).eval s+((build d 1 c).coeff 0).eval s =
   ∑j,c j*(s^j.val.2*y^j.val.1):=by
 change y*((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 1).eval s +
  ((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 0).eval s=_
 rw[finsetSum_coeff,finsetSum_coeff,eval_finsetSum,eval_finsetSum,
  Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 rintro ⟨⟨j,i⟩,hi⟩ _
 have h:=(mem_shape.mp hi).2
 rcases show j=0∨j=1 by omega with rfl | rfl <;>
  simp[coeff_monomial,eval_monomial]
 ring
theorem linear_ne{c: ↥(shape d 1)→ L}(hc:∃i,c i≠0):
  (build d 1 c).coeff 1≠0∨(build d 1 c).coeff 0≠0:=by
 obtain⟨⟨⟨j,i⟩,hi⟩,hn⟩:=hc
 rw[←build_coeff c hi] at hn
 have h:=(mem_shape.mp hi).2
 rcases show j=1∨j=0 by omega with rfl | rfl
 · exact .inl (fun hz=>hn (by rw[hz,coeff_zero]))
 · exact .inr (fun hz=>hn (by rw[hz,coeff_zero]))
end

/- IrisCurvePack -/
section
open MvPolynomial
variable{L:Type} [Field L]{d w:ℕ}
def indices(i: ↥(shape d w)):Fin 4 →₀ ℕ:=Finsupp.single 3 i.val.2+Finsupp.single 0 i.val.1
theorem inject_indices(d w:ℕ):Function.Injective (indices (d:=d) (w:=w)):=by
 rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ he
 have hu:=DFunLike.congr_fun he 0
 have hv:=DFunLike.congr_fun he 3
 simp[indices] at hu hv
 subst u'
 subst v'
 rfl
def pack(c: ↥(shape d w)→ L):MvPolynomial (Fin 4) L:=
 ∑i,monomial (indices i) (c i)
variable{c: ↥(shape d w)→ L}
theorem pack_ne(hc:∃i,c i≠0):pack c≠0:=by
 obtain⟨i,hi⟩:=hc
 intro hz
 have hh:=congrArg (fun P:MvPolynomial (Fin 4) L=>P.coeff (indices i)) hz
 simp only[pack,coeff_sum,coeff_monomial,(inject_indices d w).eq_iff,Finset.sum_ite_eq',
  Finset.mem_univ,ite_true] at hh
 exact hi hh
theorem pack_support{m:Fin 4 →₀ ℕ}(h:m∈(pack c).support):
  ∃i: ↥(shape d w),indices i=m:=by
 by_contra! hn
 apply mem_support_iff.mp h
 simp only[pack,coeff_sum,coeff_monomial,hn,ite_false,Finset.sum_const_zero]
theorem pack_degree(c: ↥(shape d w)→ L):
  (pack c).degreeOf 0≤w∧(pack c).degreeOf 1=0 ∧
  (pack c).degreeOf 2=0∧(pack c).degreeOf 3≤d:=by
 rw[←Nat.le_zero,←Nat.le_zero]
 refine⟨degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_⟩
 all_goals
  intro m hm
  obtain⟨⟨⟨j,i⟩,hi⟩,rfl⟩:=pack_support hm
  obtain⟨h₀,h₁⟩:=mem_shape.mp hi
  simp[indices,h₀,h₁]
theorem pack_eval(c: ↥(shape d w)→ L)(v:Fin 4→ L):
  eval v (pack c)= ∑j,c j*((v 3)^j.val.2*(v 0)^j.val.1):=by
 rw[pack,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[indices,monomial_add_single,←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,
  map_pow,eval_C,eval_X,eval_X,mul_assoc]
end
end Iris71.Rect
end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoValue -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable{w:K}{G:Decoders}{Γ t:Finset K}{h d u:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
theorem to_labels{P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  ∃c: ↥(shape d u)→XField,(∃i,c i≠0)∧ ∀z∈Γ,
   ∑j,c j*((seed z)^j.val.2*(physical (G z))^j.val.1)=0:=by
 obtain⟨c,hc,h⟩:=hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
 refine⟨c,hc,?_⟩
 intro z hz
 have hh:=h (point4 value G z 3) (point4 value G z 0) (hv z hz)
 have ht (i:Fin 4):baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
   scalarPoint G z i:=by
  rw[←toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
 simp only[ht] at hh
 exact hh
theorem law_le{n u d:ℕ}(hu:2≤u)
  (hn:10000*n≤10000*u+10000*d+89000*(u-1)*d):
  (n:ℚ)≤89/10*u*d+u:=by
 have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u:ℚ)-1)*d:=by
  have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d:=by exact_mod_cast hn
  rwa[Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at hh
 linarith only[hh,show(0:ℚ)≤d from Nat.cast_nonneg _]
theorem Packet.value_price(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=to_labels hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(build_grid c).1
   have hn:=hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
    ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
    (fun z hz=>(linear_eval (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=pack_degree c
   apply law_le he
   apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[pack_eval]
   exact h z hz
end Iris71.Geo
end

/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
theorem rank_grid(e:F →ₐ[k] E)(x y:F)(a b:ℕ):
  finrank k (Rect.evalGrid k (e x) (e y) a b).range=finrank k (Rect.evalGrid k x y a b).range:=by
 have he:Rect.evalGrid k (e x) (e y) a b=e.toLinearMap.comp (Rect.evalGrid k x y a b):=by
  apply LinearMap.ext
  intro p
  exact(eval_pair e x y _).symm
 rw[he,LinearMap.range_comp]
 exact(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift[Module.Finite k E](x:E)(c:k):
  (minpoly k (x+algebraMap k E c)).natDegree=(minpoly k x).natDegree:=by
 have h:IntermediateField.adjoin k ({x+algebraMap k E c}:Set E) =
   IntermediateField.adjoin k ({x}:Set E):=by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    let A:=IntermediateField.adjoin k ({x+algebraMap k E c}:Set E)
    have hx:x+algebraMap k E c∈A:=IntermediateField.subset_adjoin k _ (by simp)
    change x∈A
    simpa using A.sub_mem hx (A.algebraMap_mem c)
 rw[←IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
  ←IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable{n m u n' H:ℚ}
theorem bill_mono(h:m≤n):bill u m n' H≤bill u n n' H:=by
 have hm:0≤μ u:=(μ_pos _).le
 unfold bill error
 linarith only[h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end
section
set_option maxHeartbeats 1800000

/- IrisGeoBilling -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
def RelationPrice(k:Type)[Field k][Algebra k E](x y:E)(n' H N:ℚ):Prop:=
 ∀P:(Polynomial (Polynomial k)),Prime P→aevalAeval x y P=0 →
  0<P.natDegree→ P.natDegree≤111→0<horizontal P →
  finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
   horizontal P*P.natDegree+horizontal P+P.natDegree →
  ∃δ:ℚ,0≤δ∧δ*finrank k E ≤
   ((horizontal P:ℚ)*P.natDegree+horizontal P+P.natDegree)*
    ((horizontal P:ℚ)*n'+(P.natDegree:ℚ)*H) ∧
   N≤89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree(f:R →ₐ[Ω] E)(w:K):
  (minpoly (Generic 1) (conjugate f w)).natDegree =
   (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:=by
 rw[conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
 exact Pair.minpoly_shift ..
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
variable{u:ℚ}
theorem Marked.receipt(h:Marked J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hg:Algebra.adjoin (Generic 1) ({x,y}:Set F)= ⊤)
  (hd:lineR J<(p7000:ℚ)*lineN J)
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card:=by
 refine⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
 · intro P hp he hz _ hle
   apply h.scalar_price hf
   rw[←hy,minpoly.algHom_eq _ e.injective]
   exact(Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
 · intro P hp he hz
   left
   have hl:=(hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
   have ha:(minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree≤horizontal P:=by
    rw[←conjugate_degree f w,←hx,minpoly.algHom_eq _ e.injective]
    exact Pair.seed_degree hp.ne_zero he hz
   have ha':((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ)≤horizontal P:=
    Nat.cast_le.mpr ha
   change (Γ.card:ℚ)≤lineR J+Census.p*_ at hl
   linarith only[hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
 · intro P hp he hj ha hn hg
   have hj':P.natDegree≤111:=by
    have ht:=hn.vertical
    have hu:(P.natDegree:ℚ)<112:=by linarith only[ht]
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
   rw[←hx,←hy] at hr
   obtain⟨δ,hδ,h₁,h₂⟩:=hr P hp (by rw[←Pair.eval_pair e,he,map_zero]) hj hj' ha
    (by rw[Pair.rank_grid e];exact hg)
   have hm:finrank (Generic 1) F≤finrank (Generic 1) E:=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
   exact⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound(h:Marked J G w Γ)(hf:Fibre J f)
  (hc:Census.Caps u (lineN J) (lineR J) (lineH J))
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  (Γ.card:ℚ)≤Census.bill u (lineN J) (lineR J) (lineH J):=by
 rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
 · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   intro F _ _ _ e x y hx hy hg
   have hm:(finrank (Generic 1) F:ℚ)≤lineN J:=by
    rw[hf.degree]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
     (f:=e.toLinearMap) e.injective)
   apply le_trans _ (Census.bill_mono hm)
   apply(h.receipt hf hx hy hg hd hr).bound
   exact⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
 · have hn:(finrank (Generic 1) E:ℚ)≤1000:=by
    have hh:=(mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
    rw[hf.degree] at hd
    unfold Census.p at hh
    norm_num[p7000] at hd
    linarith only[hd,hh]
   exact(h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
    (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end

/- IrisGeoCensus -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Marked.relation(h:Marked J G w Γ)(hf:Fibre J f):
  RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card:=by
 intro P hP hz hj hj' ha hr
 have hg:Iris71.Rect.Grid P (horizontal P) P.natDegree:=⟨le_rfl,le_rfl⟩
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=h.delta hf hP.ne_zero hg hz hr
 refine⟨δ,Nat.cast_nonneg _,hh,?_⟩
 have hn:=specialize_ne_zero p7000 hg hP hj ht hQ
 have hm:=hf.member P hg hz hQ
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have he:1≤p7000*horizontal P+δ:=
  le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
 have hv:=p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
  (fun z hz=>(sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
 rw[Nat.cast_add,Nat.cast_mul,show(p7000:ℚ)=Census.p by norm_num[p7000,Census.p]] at hv
 exact hv
theorem Marked.census(h:Marked J G w Γ){u:ℚ}
  (hc:Census.Caps u (lineN J) (lineR J) (lineH J)):
  (Γ.card:ℚ)≤Census.bill u (lineN J) (lineR J) (lineH J):=by
 apply via_line h.prime h.size h.seed
 intro E _ _ _ _ _ f hf
 exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}

/- AtlasPanel71 -/
section
theorem step_size(hn:middle≤τ):57/10000≤τ-start:=by
 unfold middle start at *
 norm_num[Dual.val,Dual.unit,Certificate.rat] at hn ⊢
 linarith
theorem Schedule.upper(sd:Schedule p c E)(hm:τ≤ stopAt):τ-start≤childCap (val p.gap):=by
 refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num[start,stopAt,Dual.val,Dual.unit,Certificate.rat]))
 refine(sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
 norm_num[start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Child J k)(hl:Later N C J k start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  l.payment E Dual.gap (τ-start) J k≤(8477/200):=by
 have hh:=l.pressure (U₀:=univ (α:=Unit)) (M:=fun _=>J) (d₀:=fun _=>k)
  (t:=fun _=>τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp) (fun _ _=>hl)
  (fun _ _=>le_trans (by norm_num) (step_size hn)) (fun _ _=>sd.upper hm)
 apply sd.cap (rows:=tab)
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  surfaceJ J≤3490000∧surfaceN J<p7000:=by
 have h:=ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
 change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E))≤(8477/200) at h
 rw[←mul_div_assoc,div_le_iff₀ (show 0<4*Dual.A*Dual.V*E by
  have:=Dual.A_pos;have:=Dual.V_pos;have:=ss.scale.large;positivity)] at h
 have hj:0≤ surfaceJ J:=secondPane.surf_nn hp
 have hz:0≤ surfaceN J:=mixed_nonneg seeds_proper hp.size.le
 have h':=(mul_le_mul_of_nonneg_right (step_size hn)
  (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
 have he:=sd.high
 norm_num[Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
 constructor<;>linarith only[hj,hz,h',he]
theorem Survey.panel(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle<τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:Tuning c h)(hΓ:Γ'⊆Γ):
  Panel J c g w₀ Γ':=by
 obtain⟨hj,hz⟩:=ss.sizes sd hp hl hm hn.le
 exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end

/- AtlasLine71 -/
section
def lastAt:ℚ:=9/20000
def timeL(τ:ℚ):=τ-lastAt
theorem timeL_eq(τ:ℚ):timeL τ=τ-start+Dual.gap:=by
 norm_num[timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
 ring
theorem timeL_lo(hn:middle≤τ):155/20000≤timeL τ:=by
 rw[timeL_eq,Dual.gap]
 linarith only[step_size hn]
theorem line_capacity(l:Pane)(he:0<E)
  (hc:l.payment E Dual.gap (τ-start) P 0≤(8477/200)):
  timeL τ*l.count P*Dual.gap≤(8477/200)*(4*l.β*Dual.V*E)*E:=by
 have hh:=l.β_pos
 have hv:=Dual.V_pos
 change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2))≤(8477/200) at hc
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at hc
 rw[timeL_eq]
 linarith only[hc]
theorem Survey.line_caps(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Line J)(hl:Later N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  lineN J<p7000∧Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J):=by
 have q:Child J 0:= .inl ⟨rfl,hp⟩
 have h₁:=line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
 have h₂:=line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
 have hleft:timeL τ*lineN J≤15/2000*Census.p:=
  le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
 have hright:timeL τ*lineR J≤551/10000*Census.p:=
  le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
 have he:0<lineN J:=lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
 have hr:0≤lineR J:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.size.le
 refine⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
 have hh:=(mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
 norm_num[Census.p,p7000] at hh ⊢
 linarith only[hh]
def curveSheet(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):Dual.Curve:=
 ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N,lineN J,le_max_left _ _,lineN_nn hd⟩
def curveLoss(J:Ideal R)(τ:ℚ):=
 Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):
  N≤(curveSheet J hd τ N).N*Census.scale+curveLoss J τ:=by
 rw[←sub_le_iff_le_add]
 exact(div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Line J)(hl:Later N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:Tuning c h)(hΓ:Γ'⊆Γ):
  (curveSheet J hp.size.le τ Γ'.card).Main τ:=by
 obtain⟨hj,hz⟩:=ss.line_caps sd hp hl hm hn
 have ht':Marked J g w₀ Γ':=⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
  Γ,h,pk,ht.low,ht.high,hΓ⟩
 apply max_le
 · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
    Census.scale_pos.le
 apply div_le_div_of_nonneg_right _ Census.scale_pos.le
 exact sub_le_iff_le_add.mpr (ht'.census hz)
end
end Iris71.Geo
end
end

/- AtlasSpace71 -/
section
noncomputable section
namespace Atlas71.Multi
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
variable{μ:ℚ}{rows:Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full(h:Focus N π e lim Λ n rows)(hm:0<μ):
  (0:ℚ)<spaceMass n lim∧Fintype.card τ=n ∧
  deg ⊥ (paddedBox e F lim)=(spaceMass n lim:ℚ):=by
 have hr:=(mul_pos hm rows.pos).trans_le rows.total
 have he:∃i∈range rows.n,0<rows.R i:=by
  by_contra! hn
  exact hr.not_ge (sum_nonpos hn)
 obtain⟨i,hi,hp⟩:=he
 obtain⟨t,d,ht,he,hq⟩:=h.layer _ (mem_range.mp hi) hp
 have hs:d 0=spaceMass n lim:=hq.volume
 rw[←hs]
 exact⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total(h:Focus N π e lim Λ n rows)(hm:0<μ)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1))
  (hy:∀i∈U,low i n≤μ)
  (ha:∀i∈U,z i≤a):
  ∑i∈U,rise a (z i) (low i) (q i) (k i) n≤1:=by
 obtain⟨hW,hcard,hdeg⟩:=h.full hm
 have ht:=h.clock.inside (g:=1) hW (padded_good ..) (show(⊥ : Ideal B).IsPrime from inferInstance)
  (by rw[dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
  (by
   intro i hi
   obtain⟨m,⟨Q⟩,hb⟩:=(hh i hi).probe
   exact⟨m,Q,hb,Q.initial.ge⟩)
  hd (fun i hi=>(hy i hi).trans h.bottom) ha
 rw[tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
 exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}

/- AtlasCeiling71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
def minCut:ℚ:=start+val 5698460
def minTime:ℚ:=val 12238600
theorem minCut_le:minCut≤ minTime:=by
 norm_num[minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt:stopAt< minCut:=by
 norm_num[minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos:0< minTime:=Dual.val_pos (by decide)
theorem middle_lt:middle<stopAt:=by
 norm_num[middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt:start< middle:=by
 norm_num[middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut(ht:Early N C P start (val p.gap) τ)(sd:Schedule p c E):
  Early N C P start (val 5698460) τ:=
 ⟨ht.1,fun J hj hl hd=>(add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,Early N C (M i) start (val p.gap) τ)(hm:τ≤ stopAt):
  (∑i∈U₀,l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ))≤E*Dual.V:=by
 have hs:τ≤ minCut:=hm.trans stop_lt.le
 have ha:=hs.trans minCut_le
 have he:=hf.total (L:=fun i=>l.image (M i)) (z:=fun _=>τ) (k:=fun _=>2)
  (q:=fun i=>l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
  (low:=fun _=>parentFloor minTime start (val 5698460))
  (minTime_pos.trans_le sd.minimum)
  (U:=U₀)
  (by
   intro i hi j hj h
   have h₁:=hp i hi
   have h₂:=hp j hj
   have h₃:=l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
   exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size])))
  (fun i hi=>l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
  (fun _ _ j hj hk=>by interval_cases j;exact hs;exact ha)
  (fun _ _=>sd.minimum) (fun _ _=>ha)
 simp only[parent_rise,show min minTime (start+val 5698460)=minCut from min_eq_right minCut_le,
  ←sum_mul,←sum_div,div_mul_eq_mul_div] at he
 exact(div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:Early N C P start (val p.gap) τ)(hm:τ≤ stopAt):
  l.actual E axis P≤6150:=by
 have hh:=ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
 have he:=sd.high
 norm_num[minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
 linarith only[hh,he]
end

/- AtlasBoardSource71 -/
section
theorem invoice_equal{Q Q':Motion}(h:Lens.Invoices Q U₀ M count)
  (hL:Q'.L=Q.L)(hA:Q'.A=Q.A):Lens.Invoices Q' U₀ M count:=by
 intro F hf hx hb
 rw[hL,hA]
 exact h _ hf hx hb
theorem Stated.priceG{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:2*f≤ smallFront)(he:ρ.family≠ .base):f*ρ.G≤ρ.N:=by
 have hv:=mul_le_mul_of_nonneg_right hf h.basic.degree
 have ha:=mul_le_mul_of_nonneg_left h.front (show 0≤ smallFront from Dual.val_nn _)
 linarith only[hv,ha,(h.required he).1]
theorem Stated.priceH{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:f≤ smallBack)(he:ρ.family≠ .base):f*ρ.H≤ρ.N:=
 (mul_le_mul_of_nonneg_right (hf.trans (by norm_num[smallBack,smallFront,Dual.val,
  Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:f≤ smallBack)(he:ρ.family≠ .base):f*ρ.J≤ρ.N:=
 (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:Board N C E (val p.gap) U₀ M ax u)(ss:Survey N G C E p tab)(l₀:Lens τ ι ν)
  {Q:Motion}(hc:l₀.Compatible Q E)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
  (hz:Lens.Invoices Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.bill E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.Screen Q (M i)):
  Q.Source ℕ tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
 · intro i hi;split;exact hn i hi;exact le_rfl
 · exact fun i hi=>(Dual.val_nn _).trans (h.has i hi).basic.time
 · intro i hi
   split
   next he=>exact hp i hi (by intro he';rw[he',hb] at he;contradiction)
   rw[mul_zero]
   exact(h.has i hi).basic.samples
 · intro i hi hn' j hj hm
   split at hn'<;>[skip;contradiction]
   split at hm<;>[skip;contradiction]
   exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
    (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
 intro i hi hn'
 split at hn'<;>[skip;contradiction]
 have he:filter (u i).family:=by assumption
 have hm:=hne i hi he
 rw[ite_eq_left he]
 exact⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end

/- AtlasBoard71 -/
section
theorem Board.sources(h:Board N C E (val p.gap) U₀ M ax u)
  (ss:Survey N G C E p tab)
  (hs:Lens.Invoices p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hr:Pressure tab (val 250000) (val p.gap) (val 205000) x):
  Dual.Sources ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.recipe
 have hH:=invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨fun i hi=>(h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
 · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).priceJ r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh') (fun i hi=>(h.has i hi).kind.h r)
 · exact h.coarse ss firstPane ss.left (fun i hi=>(h.has i hi).basic.height)
    (fun i hi=>(h.has i hi).height) (fun i hi he=>((h.has i hi).zero he).2.2.1)
 exact h.coarse ss secondPane ss.right (fun i hi=>(h.has i hi).basic.reverse)
  (fun i hi=>(h.has i hi).reverse) (fun i hi he=>((h.has i hi).zero he).2.2.2)
end

/- AtlasDesk71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Certificate (Bin Table PayTable Prefix)
variable{b₀:Bin}
def Designed(p:Parameters):= ∃b₀:Bin,
 Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p∧b₀.table.H (b₀.table.size-1)≤525*100000000∧b₀.table.B (b₀.table.size-1)≤1496*100000000∧ ∀L:Layers (val p.mass),PayTable L 1024 100000000 b₀.X
theorem end_sum{T:Certificate.Table}{f:ℕ→ℕ}(hT:T.Valid)
  (hw:Prefix U₀ w t 100000000 T.size T.right f)
  (ht:∀i∈U₀,t i≤ stopAt)(hf:∀i<T.size,f i≤n*100000000):
  (∑i∈U₀,w i)≤(n:ℚ):=by
 have hn:=Nat.sub_lt hT.pos (show 0<1 by decide)
 have hh:=hw _ hn
 change (∑j∈U₀ with t j≤val (T.right (T.size-1)),w j)≤val (f (T.size-1)) at hh
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
 exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse(h:Designed p)(hm:Mass U₀ w t start stopAt)
  (hh:CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t):
  (∑i∈U₀,w i)≤1496:=by
 obtain⟨b,hv,_,hb,hx⟩:=h
 have q:=hv.coarse (hx tab) hh hm
 have hn:=Nat.sub_lt hv.grid.pos (show 0<1 by decide)
 have hs:=q.pref _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.B (b.table.size-1)) at hs
 rw[filter_true_of_mem (fun i hi=>(hm.hi i hi).trans (Dual.val_le.mpr hv.grid.last))] at hs
 exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.val_whole 1496))
theorem Designed.strongG(h:Designed p)(hh:p.G.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,w i)≤413:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.strongG (hx tab) hh
 exact_mod_cast end_sum (n:=413) hv.grid q ht (fun i hi=>(hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH(h:Designed p)(hh:p.H.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,w i)≤525:=by
 obtain⟨b,hv,hc,_,hx⟩:=h
 have q:=hv.strongH (hx tab) hh
 have hn:=Nat.sub_lt hv.grid.pos (show 0<1 by decide)
 have hm:=q _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.H (b.table.size-1)) at hm
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hv.grid.last))] at hm
 exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.val_whole 525))
theorem Designed.weakG(h:Designed p)(hh:p.g.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt)(hl:∀i∈U₀,start≤t i):
  (∑i∈U₀,w i)≤831:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
 exact_mod_cast end_sum (n:=831) hv.grid q.pref ht (fun i hi=>(hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate(ss:Survey N G C E p tab)(hd:Designed p)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,Early N C (M i) start (val p.gap) (t i))
  (hz:∀i∈U₀,start≤t i)(hm:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,l.actual E (ax i) (M i))≤1496:=by
 apply hd.coarse (tab:=tab) ⟨fun i hi=>l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
 rw[ss.recipe.G.heavy,ss.recipe.G.volume]
 exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak(ss:Survey N G C E p tab)(hd:Designed p)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:Early N C P start (val p.gap) τ)(hz:start≤τ)
  (hm:τ≤ stopAt):l.actual E axis P≤1500:=by
 apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
 simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (t:=fun _=>τ) (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>ht) (fun _ _=>hz) (fun _ _=>hm)
end
end Iris71.Geo
end
end
end
end
section
set_option autoImplicit false
noncomputable section
namespace Iris71.Geo
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
theorem Survey.cross(ss:Survey N G C E p tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:LayerData threeSlots (rest orderBoth limits)
   (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact transverse_rank (ss.box t) hr q u

theorem Survey.synchronized(ss:Survey N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData threeSlots (rest orderBoth limits)
    (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
local instance revInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}

theorem reverse_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 limits)
  (q:LayerData fourSlots (rest orderT limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e):
  ((wt (seedF slots 1) f:ℚ)+1)/277200≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=LayerData.first_width (n:=2) alignT hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₃:=unit4 (E:=fourSlots) (rest orderT limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderS limits) hb
 have hd:d 0=spaceMass 4 (rest orderT limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderS limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS limits 0=277199:=rfl
 have hi':orderT (.inl 0)=0:=rfl
 have hl':rest orderT limits 0=3611999:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (seedF slots 0) f:ℚ)≤3611999:=by
  exact_mod_cast (show wt (seedF slots 0) f≤3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
 have h₁:(wt (seedF slots 1) f:ℚ)≤277199:=by
  exact_mod_cast (show wt (seedF slots 1) f≤277199 from ((box_mem slots).mp (hv hf)).2.2 1)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])

theorem reverse_rank
  (hv:U≤boxSpace slots Ω 88021 28892 limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((limits u:ℚ)+1)))
  (q:LayerData fourSlots (rest orderT limits)
   (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 1) (generic slotsT Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (multiple c V)≤(wt (seedF slots 1) f+1) *
   finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)):=by
  rw[rank_multiple_eq hc,lift_multiple,
   rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
  have hh:=alignT.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignT.box_le hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':rest orderT limits 0=3611999:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
theorem Survey.reverseSynchronized(ss:Survey N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData fourSlots (rest orderT limits)
    (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.right.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,reverse_rank (ss.box t) hm q u⟩
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
local instance shadowInf:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f F:R}{r:ℚ}{d:ℕ→ℕ}

/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def faceLoss(f:R):ℚ:=
 3/4*(staticFee slots f/spaceVolume)+(wt (seedF slots 1) f:ℚ)*88024/(4*277200)







variable{N:Net Ω (Fin 5)}{C D:ℕ}{z k:ℚ}
local notation "unitC" => Atlas71.Physical.factor

/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def Shadow(N:Net Ω (Fin 5))(C:ℕ)(z k:ℚ):Prop:=
 ∀{t:ℕ} {r:ℚ} {d:ℕ→ℕ},t≤N.T →
 ∀p:LayerData fourSlots (rest orderS limits)
  (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
  p.four.r₁≤1-k*((t:ℚ)/unitC C-z)

end
end Iris71.Geo
end
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
end

section

variable{Q:Motion}{t₀ b₀:ℚ}




end
end Iris71.Geo
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
namespace Iris71.Certificate
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
/- A moving level gives a linear bound on the quotient of the first two
residuals, for any nonnegative choice of tangent parameter. -/
section
variable{x y r R p a T L u v b:ℚ}

private theorem agm_pair(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]

private theorem agm_four{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
 linarith only[h₁,h₂]

def motionSlope(a T u:ℚ):ℚ:=T*(1+u^2)-2*u*a
def motionGK(a T u v b:ℚ):ℚ:=3*b*T-2*v*motionSlope a T u
def motionGW(a T L p u v b:ℚ):ℚ:=T*(1+b*(4*p-1))+4*v*u*(a-L)
def motionGC(a T u v b:ℚ):ℚ:=256*motionGK a T u v b*v^2*T^3
def motionHK(a T u v:ℚ):ℚ:=T-3*v*motionSlope a T u
def motionHW(a T L p u v:ℚ):ℚ:=T*p+6*v*u*(a-L)
def motionHC(a T u v:ℚ):ℚ:=256*motionHK a T u v*v^3*T^3

theorem motion_tangent(hT:0<T)(hu:0≤u)(hx:0<x)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  T*(r/x)≤ motionSlope a T u*x+2*u*(a-L):=by
 have h₁:=mul_le_mul_of_nonneg_left (le_max_right 0 (L-a*(1-x)))
  (show 0≤2*u*T*x by positivity)
 have h₂:=sq_nonneg (max 0 (L-a*(1-x))-u*T*x)
 rw[←mul_div_assoc,div_le_iff₀ hx]
 apply le_of_mul_le_mul_left _ hT
 unfold motionSlope
 linarith only[hcost,h₁,h₂]

/-- The pressure bound and the unit bound on y may be blended with any b in [0,1]. -/
theorem motionG_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0< motionGK a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*p)(hvol:x*R≤y*r^2)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionGW a T L p u v b∧motionGC a T u v b*R≤ motionGW a T L p u v b^4:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionGK a T u v b*x+T*y+2*(v*T*(r/x))≤ motionGW a T L p u v b:=by
  unfold motionGK motionGW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤ motionGK a T u v b*x+T*y+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^2:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionGC a T u v b*(x*y*(r/x)^2):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionGC;positivity)
  _=256*(motionGK a T u v b*x)*(T*y)*(v*T*(r/x))^2:=by unfold motionGC;ring
  _≤_:=(agm_four (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)

theorem motionH_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hk:0< motionHK a T u v)(hx:0<x)(hr₂:0≤r)
  (hcap:x≤p)(hvol:x^2*R≤r^3)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionHW a T L p u v∧motionHC a T u v*R≤ motionHW a T L p u v^4:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionHK a T u v*x+v*T*(r/x)+2*(v*T*(r/x))≤ motionHW a T L p u v:=by
  unfold motionHK motionHW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,mul_le_mul_of_nonneg_left hcap hT.le]
 have hpos:0≤ motionHK a T u v*x+v*T*(r/x)+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionHC a T u v*(x*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionHC;positivity)
  _=256*(motionHK a T u v*x)*(v*T*(r/x))*(v*T*(r/x))^2:=by unfold motionHC;ring
  _≤_:=(agm_four (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)
end

/- Exact signed integer form. All parameters except the rank strip use scale S. -/
def motionSlopeZ(S a T u:ℕ):ℤ:=(T:ℤ)*((S:ℤ)^2+(u:ℤ)^2)-2*(u:ℤ)*S*a
def motionGKZ(S a T u v b:ℕ):ℤ:=
 3*(b:ℤ)*T*(S:ℤ)^2-2*(v:ℤ)*motionSlopeZ S a T u
def motionGWZ(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+b*(4*(p:ℤ)-S))+4*(v:ℤ)*u*S*((a:ℤ)-L)
def motionHKZ(S a T u v:ℕ):ℤ:=
 (T:ℤ)*(S:ℤ)^3-3*(v:ℤ)*motionSlopeZ S a T u
def motionHWZ(S a T L p u v:ℕ):ℤ:=
 (p:ℤ)*T*(S:ℤ)^2+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionGTest(n S a T L p u v b i:ℕ):Bool:=
 let k:=motionGKZ S a T u v b
 let w:=motionGWZ S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^2*(T:ℤ)^3*(S:ℤ)^7*i))

def motionHTest(n S a T L p u v i:ℕ):Bool:=
 let k:=motionHKZ S a T u v
 let w:=motionHWZ S a T L p u v
 decide (0<T∧0<v∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^3*(T:ℤ)^3*(S:ℤ)^6*i))

section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}

private theorem cert_contra{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:strip n i<R)
  (hw:(w:ℚ)=W*(S:ℚ)^4)
  (hc:(c:ℚ)=C*(S:ℚ)^16)
  (ht:w<0∨w^4*n≤c*i)
  (hC:0<C)(h:0≤W∧C*R≤W^4):False:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 rcases ht with ht | ht
 · have hw':(w:ℚ)<0:=by exact_mod_cast ht
   rw[hw] at hw'
   exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
 · have htt:(w:ℚ)^4*(n:ℚ)≤(c:ℚ)*(i:ℚ):=by exact_mod_cast ht
   rw[hw,hc] at htt
   have hh:W^4*(n:ℚ)≤C*i:=by
    apply le_of_mul_le_mul_left _ (pow_pos hS' 16)
    linarith only[htt]
   have hi:=(div_lt_iff₀ hn').mp hr
   linarith only[hh,mul_lt_mul_of_pos_left hi hC,mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_mono{a T L:ℚ}(hL:L≤ m)
  (hcost:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionGTest.sound(hS:0<S)(hn:0<n)
  (htest:motionGTest n S a T L p u v b i=true)(hr:strip n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*rat S p)(hvol:x*R≤y*r^2)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionGTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (motionGKZ S a T u v b:ℚ) =
    motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold motionGKZ motionSlopeZ motionGK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(motionGKZ S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionG_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
  hcap hvol (cost_mono hL hcost)
 refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionGC;positivity) h
 · unfold motionGWZ motionGW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionGC
   change _=256*_*((v:ℚ)/S)^2*((T:ℚ)/S)^3*_
   field_simp

theorem motionHTest.sound(hS:0<S)(hn:0<n)
  (htest:motionHTest n S a T L p u v i=true)(hr:strip n i<R)
  (hx:0<x)(hr₂:0≤r)(hcap:x≤rat S p)(hvol:x^2*R≤r^3)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionHTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have heq:
   (motionHKZ S a T u v:ℚ) =
    motionHK (rat S a) (rat S T) (rat S u) (rat S v)*(S:ℚ)^4:=by
  unfold motionHKZ motionSlopeZ motionHK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionHK (rat S a) (rat S T) (rat S u) (rat S v):=by
  have hq:0<(motionHKZ S a T u v:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionH_le hT' (rat_nonneg S u) hv' keys hx hr₂ hcap hvol (cost_mono hL hcost)
 refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionHC;positivity) h
 · unfold motionHWZ motionHW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionHC
   change _=256*_*((v:ℚ)/S)^3*((T:ℚ)/S)^3*_
   field_simp

end
end
section
variable{n S a T L p u v b i:ℕ}{R x y r m a₀:ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
section
variable{x y r R p a T L u v b:ℚ}

private theorem agm_five{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]

def motionJK(a T u v b:ℚ):ℚ:=4*b*T-3*v*motionSlope a T u
def motionJW(a T L p u v b:ℚ):ℚ:=T*(1+4*b*p)+6*v*u*(a-L)
def motionJC(a T u v b:ℚ):ℚ:=3125*motionJK a T u v b*v^3*T^4

theorem motionJ_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0< motionJK a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*p)(hvol:x^2*R≤y*r^3)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionJW a T L p u v b∧motionJC a T u v b*R≤ motionJW a T L p u v b^5:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionJK a T u v b*x+T*y+3*(v*T*(r/x))≤ motionJW a T L p u v b:=by
  unfold motionJK motionJW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤ motionJK a T u v b*x+T*y+3*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionJC a T u v b*(x*y*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionJC;positivity)
  _=3125*(motionJK a T u v b*x)*(T*y)*(v*T*(r/x))^3:=by unfold motionJC;ring
  _≤_:=(agm_five (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)


end

def motionJKZ(S a T u v b:ℕ):ℤ:=
 4*(b:ℤ)*T*(S:ℤ)^2-3*(v:ℤ)*motionSlopeZ S a T u
def motionJWZ(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+4*(b:ℤ)*p)+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionJTest(n S a T L p u v b i:ℕ):Bool:=
 let k:=motionJKZ S a T u v b
 let w:=motionJWZ S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^5*n≤3125*k*(v:ℤ)^3*(T:ℤ)^4*(S:ℤ)^9*i))

section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}

private theorem cert_J_contra{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:strip n i<R)
  (hw:(w:ℚ)=W*(S:ℚ)^4)
  (hc:(c:ℚ)=C*(S:ℚ)^20)
  (ht:w<0∨w^5*n≤c*i)
  (hC:0<C)(h:0≤W∧C*R≤W^5):False:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 rcases ht with ht | ht
 · have hw':(w:ℚ)<0:=by exact_mod_cast ht
   rw[hw] at hw'
   exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
 · have htt:(w:ℚ)^5*(n:ℚ)≤(c:ℚ)*(i:ℚ):=by exact_mod_cast ht
   rw[hw,hc] at htt
   have hh:W^5*(n:ℚ)≤C*i:=by
    apply le_of_mul_le_mul_left _ (pow_pos hS' 20)
    linarith only[htt]
   have hi:=(div_lt_iff₀ hn').mp hr
   linarith only[hh,mul_lt_mul_of_pos_left hi hC,mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_J_mono{a T L:ℚ}(hL:L≤ m)
  (hcost:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionJTest.sound(hS:0<S)(hn:0<n)
  (htest:motionJTest n S a T L p u v b i=true)(hr:strip n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*rat S p)(hvol:x^2*R≤y*r^3)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionJTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (motionJKZ S a T u v b:ℚ) =
    motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold motionJKZ motionSlopeZ motionJK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(motionJKZ S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionJ_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
  hcap hvol (cost_J_mono hL hcost)
 refine cert_J_contra hS hn hr ?_ ?_ htest (by unfold motionJC;positivity) h
 · unfold motionJWZ motionJW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionJC
   change _=3125*_*((v:ℚ)/S)^3*((T:ℚ)/S)^4*_
   field_simp

variable{a₀:ℚ}


end
end
section
variable {n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:Residual4 R}{U:Residual3 R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
/-- A residual cap at the proposed row width. Taking p at least S
recovers the unconditional unit upper bound. -/
def jointLimit (n S t s b v r «X» p p₂ p₃ i : ℕ) : Bool :=
 decide (S≤p ∨
  ((s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤ 100*p+shadowSlope*«X») ∨
  (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p+shadowSlope*«X»)) ∨
  t ≤ «X» ∧ 0 < v ∧ capTest n S s b v r («X»-t) p p₂ p₃ i)

theorem jointLimit.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointLimit n S t s b v r «X» p p₂ p₃ i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
  P.r₁≤rat S p:=by
 have hS₀:0<S:=by omega
 unfold jointLimit at h
 rcases of_decide_eq_true h with hp | hshade | ⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 · exact shadowLimit hS hshade hSlope hw
 have htw:rat S t<w:=((rat_le hS₀).mpr ht).trans_lt hw
 exact(capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le

def jointGTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionGTest n S a T («X»-z) p u l f i

def jointHTest (n S t s b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionHTest n S a T («X»-z) p u l i

theorem jointGTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
  (hcost:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
   (rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointGTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 let y:=min 1 (4*P.r₁-3*U.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
 have hy₁:y≤1:=min_le_left ..
 have ha:3*U.r₁+y≤4*rat S p:=by
  have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have hvol:U.r₁*R≤y*U.r₂^2:=by
  calc
   U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
   _=y*(U.r₁*U.r₃):=by ring
   _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
 have hlt:=motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
  hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

theorem jointHTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hcost:(max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
   (rat S T)^2*(P.r₁^2-P.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointHTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 have hlt:=motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
  (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

end
end Iris71.Certificate
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:Residual4 R}{U:Residual3 R}
def jointJTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionJTest n S a T («X»-z) p u l f i

theorem jointJTest.sound{V:Residual4 R}(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (hcost:(max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
   (rat S T)^2*(V.r₁^2-V.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointJTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
 have hy₁:y≤1:=min_le_left ..
 have ha:4*V.r₁+y≤1+4*rat S p:=by
  have hd:y≤1+4*P.r₁-4*V.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have h₁:=V.toResidual3.pos₁ hR₀
 have h₂:=V.toResidual3.pos₂ hR₀
 have h₃:=V.toResidual3.pos₃ hR₀
 have hvol:V.r₁^2*R≤y*V.r₂^3:=by
  calc
   _≤V.r₁^2*(y*V.r₄):=mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
   _=y*(V.r₁^2*V.r₄):=by ring
   _≤y*V.r₂^3:=by
    apply mul_le_mul_of_nonneg_left _ hy.le
    apply le_of_mul_le_mul_left _ h₂
    calc
     _=V.r₁^2*(V.r₂*V.r₄):=by ring
     _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
     _=(V.r₁*V.r₃)^2:=by ring
     _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
     _=_:=by ring
 have hlt:=motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

def jointTest (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 if mode = 3 then jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i
 else if mode = 4 then jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i
 else jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i

theorem jointTest.sound{a₀ z₀:ℚ}
  (hn:0<n)(hS:S=100000000)(hs:0<s)(hb:0<b)(hr:0<r)
  (h : jointTest mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:Motion.Alignment P mode U)
  (ha:a₀≤rat S a)(hz:z₀≤rat S z)
  (hcost:(max 0 (w-z₀-a₀*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 have hc:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂):=by
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
   (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
   hcost
 cases hlink with
 | base V hv=>exact jointGTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
 | left=>exact jointHTest.sound hn hS hs hb hr h hP hSlope hQ hR hc
 | right V hv=>exact jointJTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc

end Iris71.Certificate
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Physical
open Koala7000.IsolatedJet22J (Poly4)
theorem reviseCore{C:Ideal Poly4}(h:Quartz71.Census.Core C):Quartz72.Census.Core C:=
 ⟨h.isPrime,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p⟩
end Iris71.Physical
end
/- IrisPhysicalHeight -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz72.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
local instance:Infinite BaseField:=
 Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
  (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
theorem n3S4{I:Ideal Poly4}{H:ℕ}(h:deg4Cap I (1,0,0,0)≤H):
  PoleBound I 0 H:=by
 intro D hC
 rw[Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
 unfold Window.weight Window.pole at h
 rw[←RevisedBezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
 exact_mod_cast h
theorem Ready.pole72(h:Ready Ω y S)(c:Chart J g y)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(ht:y 0∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 0 H:=by
 apply n3S4
 apply LE.le.trans _ hle
 apply h.cap c (by unfold Chamber4;decide) hv
 apply realize_support
 rw[flat_single]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,hv.1,map_one g⟩
 · rw[Set.mem_singleton_iff] at hd
   rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
   exact ht
end Iris71.Physical
end

/- IrisPhysicalPlaces -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable{C:Ideal Poly4}{a d:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
abbrev n0aq(hC:Witness C a):=FiberX L (CurveK4 C hC)
def n5kx(hC:Witness C a):n0aq hC ≃+* (Poly3Z ⧸ C.map toPoly3Z):=
 (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem n5ky(hC:Witness C a)(r:BaseField):
  n5kx hC (algebraMap (RatFunc L) (n0aq hC) (baseFieldEquivRatFunc r)) =
   algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r):=by
 rw[←evalFX_C]
 change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C]
 rfl
theorem n5kz(hC:Witness C a)(i:Fin 3):
  n5kx hC (evalFX hC (MvPolynomial.X i.castSucc)) =
   Ideal.Quotient.mk _ (MvPolynomial.X i):=by
 change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc))=_
 rw[toPoly3Z_X_lt]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
variable(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d)
def n2hC:n0aq hc ≃ₐ[RatFunc L] n0aq hd where
 __:=((n5kx hc).trans (swapPayload y).toRingEquiv).trans (n5kx hd).symm
 commutes' r:=by
  obtain⟨u,rfl⟩:=baseFieldEquivRatFunc.surjective r
  apply(n5kx hd).injective
  change n5kx hd ((n5kx hd).symm (swapPayload y (n5kx hc (algebraMap (RatFunc L) (n0aq hc) (baseFieldEquivRatFunc u)))))=_
  rw[RingEquiv.apply_symm_apply,n5ky,n5ky,AlgEquiv.commutes]
theorem n2hD:
  n2hC hc hd (evalFX hc (MvPolynomial.X 1))=evalFX hd (MvPolynomial.X 0):=by
 apply(n5kx hd).injective
 change n5kx hd ((n5kx hd).symm (swapPayload y
  (n5kx hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
   n5kx hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
 rw[RingEquiv.apply_symm_apply,n5kz,n5kz,swap_payload_mk,
  MvPolynomial.rename_X]
 rfl
end Iris71.Physical
end

/- IrisPhysicalPole -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
variable{C:Ideal Poly4}{a d:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
def n4To(hc:Witness C a)(i:Fin 4):=
 poleDivOfSet hc ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
theorem n4Tp(hc:Witness C a)(i:Fin 4)(v:Place (RatFunc L) (n0aq hc)):
  n4To hc i v =
   ((max 0 (-Place.ord (RatFunc L) (n0aq hc) v (evalFX hc (MvPolynomial.X i)))).toNat:ℤ):=by
 classical
 let S:=({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
 have hs:S.toFinite.toFinset={0,Finsupp.single i 1}:=by ext;simp[S]
 have ho:Place.ord (RatFunc L) (n0aq hc) v 1=0:=by simp[Place.ord]
 unfold n4To
 rw[poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
 simp[MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
theorem n4Tr(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d):
  Divisor.deg (RatFunc L) (n0aq hd) (n4To hd 0) =
  Divisor.deg (RatFunc L) (n0aq hc) (n4To hc 1):=by
 obtain⟨e,_,ho,he⟩:=exists_place_equiv_of_ringEquiv (n2hC hc hd)
 have hv (P:Place (RatFunc L) (n0aq hc)):n4To hd 0 (e P)=n4To hc 1 P:=by
  rw[n4Tp,n4Tp,←n2hD hc hd,ho]
 have hs:(n4To hd 0).support=(n4To hc 1).support.map e.toEmbedding:=by
  ext Q
  simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine⟨e.symm Q,?_,e.apply_symm_apply Q⟩
    rwa[←hv,e.apply_symm_apply]
  · rintro ⟨P,hP,rfl⟩
    rwa[hv]
 unfold Divisor.deg
 rw[Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
 exact Finset.sum_congr rfl fun P _=>by simp only[Equiv.toEmbedding_apply,hv,he]
variable{Ω σ:Type*} [Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra Ω E][IsScalarTower BaseField Ω E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.n3S3(h:Ready Ω y S)(c:Chart J g y)
  (ht:Transcendental BaseField (y 1))
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(hx:y 1∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 1 H:=by
 have h':=h.flip ht
 obtain⟨d,hd⟩:=(reviseCore h'.core).witness
 have hp:=h'.pole72 c.flip hv hx hle d hd
 intro a hc
 exact(n4Tr hc hd).symm.trans_le hp
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable{Ω E σ:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E][Normal BaseField Ω]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{W:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
variable[Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
variable[Algebra RatZ (FieldOf Ω)][IsScalarTower RatZ (FieldOf Ω) E][Module.Finite (FieldOf Ω) E]
variable{r:I→K}{G F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Data.jet72{keep:Keep}{s:Cap4}(c:Data J g y (point4 keep G) Γ)
  (h:Quartz72.Input r G t B V F a w)(hΓ:Γ⊆t){k:ℕ}(hFloor:B.natDegree-a≤k)(hTop:k≤5526)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)
  (h0:Transcendental BaseField (y 0))
  (hk:Admissible keep s)(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178305 (131071+k) s<129*p7000)
  (hy:∀i,y i=0∨Finsupp.single i 1∈Quartz71.Census.Slice s)
  (hW:Good W)(hw:∀m∈Quartz71.Census.Slice s,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178305 (131071+k) s:ℚ)*mixed J [W]:=by
 rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
  with hl|hr
 · have hmin:(89000:ℚ)≤Kcost1 178305 (131071+k) s:=by
    exact_mod_cast (le_max_left _ _:89000≤Kcost1 178305 (131071+k) s)
   have hh:=mixed_nonneg (l:=[W]) (I:=J) (by simpa[ProperList] using hW) c.small
   linarith only[hl,hh,mul_le_mul_of_nonneg_right hmin hh]
 · have he:=h.spanning hΓ (k:=k) hFloor hTop ⟨keep.first,keep.second⟩ hk hch hp heps (reviseCore hr.core) hr.spans c.evaluation
   push_cast at he
   refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
   apply realize_support
   rw[←slice_flat]
   rintro _ ⟨m,hm,rfl⟩
   rw[window_eval]
   exact hw _ hm
theorem Data.n4d0{U T:Submodule Ω (MvPolynomial σ Ω)}{b:ℕ}
  (c:Data J g y (rectPoint G) Γ)(h:Quartz72.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)(hb:1≤b)
  (h0:Transcendental BaseField (y 0))(h1:Transcendental BaseField (y 1))(h2:y 2=0)
  (hU:Good U)(hu:y 0∈U.map g.toLinearMap)(hT:Good T)(ht:y 1∈T.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*mixed J [T]):=by
 obtain⟨M,hm,he,hw⟩:=rectangle_system 1158 b c.small hU hu hT ht
 have hy (i:Fin 3):y i=0∨Finsupp.single i 1∈Rectangle 1158 b:=by
  fin_cases i
  · exact .inr (by simp[Rectangle])
  · exact .inr (by simp[Rectangle,hb])
  · exact .inl h2
 rcases c.alternative hv hn h0 (by simp[Rectangle]) (rectangle_finite 1158 b) hy hm hw hspan
  with hl|hr
 · rw[he] at hl
   norm_num at hl
   linarith only[hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
 · obtain⟨H,hH⟩:=mixed_nat hU c.small
   obtain⟨n,hn⟩:=mixed_nat hT c.small
   rw[hH,hn]
   exact_mod_cast h.rectangle hΓ (reviseCore hr.core) hr.spans (hr.pole72 c.toChart hU hu hH.le)
    (hr.n3S3 c.toChart h1 hT ht hn.le) c.evaluation
end
end Iris71.Physical
end
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def n0aC(g:Decoders)(w:K)(t:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (B V:Polynomial K) (F:Decoders) (a:ℕ),
  Chord r g t B V F a w∧(∀z∈t,178305≤(marks r (g z)).card)∧(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h
variable{g:Decoders}{w:K}{t:Finset K}{h:ℕ}
theorem n0aC.input(p:n0aC g w t h)(hl:968≤h)(hu:h≤5526):
  ∃r B V F a,Quartz72.Input r g t B V F a w∧B.natDegree-a≤h:=by
 obtain⟨r,B,V,F,a,hc,hh,he⟩:=p
 exact⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end
section
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.n2zC(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:n0aC G w t h)(hl:968≤h)(hh:h≤5526)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178305 (131071+h) s<129*p7000)
  {W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178305 (131071+h) s:ℚ)*mixed J [W]:=by
 obtain⟨r,B,V,F,a,hI,he⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 exact(hf.jet_data hd hz hs (pick s)).jet72 hI hΓ he hh hs (by exact_mod_cast hn) h0
  (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.n4d1(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (ht:Nonconstant J 4)(hz:On G w J Γ)(p:n0aC G w t h)
  (hl:968≤h)(hh:h≤5526)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){b:ℕ}(hb:1≤b)
  (hspan:∀q,aeval (R:=Generic 1) (pair f w) q ∈
   space (Generic 1) (pair f w) (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*lineR J):=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 have h1:Transcendental BaseField (conjugate f w):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
 exact(hf.rect_data hd hz hs).n4d0 hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
  (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
theorem Fibre.n14L(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:n0aC G w t h)(hl:968≤h)(hh:h≤5526)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178305 (131071+h) s<129*p7000){q:ℕ}
  (hD:s.1≤q)(hW:88024*s.2.2.2≤28896*q)
  (hspan:∀p,aeval (R:=Generic 1) (jet f (pick s)) p ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178305 (131071+h) s:ℚ)*(q*lineH J):=
 (hf.n2zC hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
  (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Polynomial
variable{E D:Type} [Field E][Field D][Algebra D E][Module.Finite D E]
variable{J:Ideal R} [Algebra Ω E][Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
variable[Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.n4PI(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:n0aC G w t h)(hl:968≤h)(hh:h≤5526)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1159):
  (Γ.card:ℚ)≤(51531/5)*lineH J:=by
 obtain⟨he,hK⟩:=Quartz72.Curve.cost_rectangle
  ((Quartz72.Curve.lam_mono (T:=178305) (L0:=(1158,0,0,0))
   (show 131071+h≤136597 by omega)).trans (by decide))
 have hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1158,0,0,0))) q ∈
   space (Generic 1) (jet f (pick (1158,0,0,0))) (Quartz71.Census.Slice (1158,0,0,0)):=by
  have hy:jet f (pick (1158,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
  rw[hy]
  exact scalar_caps (d:=1158) hs
 have h₀:0≤lineH J:=div_nonneg
  (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
  (by norm_num)
 have h₁:=hf.n14L hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) (by decide)
  he (q:=1158) le_rfl (by decide) hspan
 have hk:(Kcost1 178305 (131071+h) (1158,0,0,0):ℚ)≤89000:=by exact_mod_cast hK
 norm_num at h₁
 linarith only[h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable{w:K}{G:Decoders}{Γ t:Finset K}{h d u:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem n0aC.value_price(p:n0aC G w t h)(hl:968≤h)(hh:h≤5526)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=to_labels hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(build_grid c).1
   have hn:=hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
    ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
    (fun z hz=>(linear_eval (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=pack_degree c
   apply law_le he
   apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[pack_eval]
   exact h z hz
end
end Iris71.Geo
end
end
