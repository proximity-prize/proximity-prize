import ProximityPrize.SubmissionLower.Sky044
import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.LinesPhysical7112
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
theorem Survey.cross (ss : Survey N G C E p tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact transverse_rank (ss.box t) hr q u
theorem Survey.synchronized (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end Iris71.Geo
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance revInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}
theorem reverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits)
    (q : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 1) f : ℚ)+1)/277200 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderT limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have hd : d 0 = spaceMass 4 (rest orderT limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
  have hi' : orderT (.inl 0) = 0 := rfl
  have hl' : rest orderT limits 0 = 3611999 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
  have h₁ : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from ((box_mem slots).mp (hv hf)).2.2 1)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])
theorem reverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsT Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 1) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
    have hh := alignT.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignT.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderT limits 0 = 3611999 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
theorem Survey.reverseSynchronized (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.right.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,reverse_rank (ss.box t) hm q u⟩
end Iris71.Geo
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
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
end Iris71.Geo
end
end
section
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
theorem Board.fixed_moment{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:Board N C E (val p.gap) U₀ M ax u)(ss:Survey N G C E p tab)(l₀:Lens τ ι ν)
  {Q:Motion}(hc:l₀.Compatible Q E)
  (hz:Lens.Invoices Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.bill E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.Screen Q (M i)):
  l₀.FixedSource N C Q tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.source_fixed (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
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
section
variable{Q:Motion}{t₀ b₀:ℚ}
theorem Survey.linkG(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:baseLens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.synchronized hi hR
 exact⟨u.four,q.three,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.base q.three hc,
  h.layer I hI hpos i hi hR j d hj he q⟩
theorem Survey.linkH(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:firstPane.lens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,u⟩:=ss.left.layer i hi hR
 exact⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.left,
  h.layer I hI hpos i hi hR j d hj he u⟩
theorem Survey.linkJ(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:secondPane.lens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reverseSynchronized hi hR
 exact⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.right q.four hc,
  h.layer I hI hpos i hi hR j d hj he q⟩
theorem Board.linked_sources(h:Board N C E (val p.gap) U₀ M ax u)
  (ss:Survey N G C E p tab)
  (hs:Lens.Invoices p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hr:firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x):
  Dual.LinkedSources ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.recipe
 have hH:=invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨h.sources ss hs hL htot (hr.pressure ss.left),?_,?_,?_,?_,?_⟩
 · apply ss.linkG hSh hr
   exact h.fixed_moment ss baseLens r.G hs Family.strongG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · apply ss.linkH hSh hr
   exact h.fixed_moment ss firstPane.lens (r.H firstPane) hH Family.strongH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · apply ss.linkJ hSh hr
   exact h.fixed_moment ss secondPane.lens (r.H secondPane) hH Family.strongJ Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).priceJ r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · apply ss.linkG hSh hr
   exact h.fixed_moment ss baseLens r.g hg Family.useG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · apply ss.linkH hSh hr
   exact h.fixed_moment ss firstPane.lens r.h hh Family.useH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh') (fun i hi=>(h.has i hi).kind.h r)
end
end Iris71.Geo
end
end
