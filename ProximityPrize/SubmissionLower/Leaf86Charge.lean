import ProximityPrize.SubmissionLower.Leaf86Span
import ProximityPrize.SubmissionLower.Mix86Fast

set_option Elab.async false
set_option autoImplicit false

namespace Research6966.Leaf86
open Polynomial Finset Module
open K1_14 (FX Seeds Jet L Shape)
open K1_14_1 (PoleData CRTLift centerEval jetConstant)
open K1_14_3 (SeedField SeedClosure Parent Surface fibreRow ProjectedProduct)
open PadeRank (Plane)
open KoalaRect (rectEvaluated rectComplete area)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev f:=algebraMap SeedField E


open Koala6978.Band2429.BankNumbers (side rectSlots)
open PadeResidualBank (residual residual_caps)
open Mix86 (front tail front_le tail_le graph_bound)

/-- Select how many graph restrictions to apply to the integral quotient.
The clipping makes the witness valid independently of its numerical quality. -/
def target (b j k r n o a:ℕ) : ℕ :=
  let v:=a+o-1
  let δ:=(n-(2*a-1))*(n+o)+v*v
  let num:=n*k*(n+o)+v*((n+o)*j+b)
  let den:=(b+(a-1)*(j-1))*(n+o)+v*(k*n+o*r)
  (num-den)/δ

def clipped (b j k r n o a:ℕ) : ℕ :=
  min k (min j (min (b/a) (target b j k r n o a)))

def bill (b j k r n o a:ℕ) : ℕ :=
  let t:=clipped b j k r n o a
  front b j k a n t + tail (b-a*t) (j-t) (k-t) r n o

theorem scalar (V:Submodule E (Plane E)) (b j k r:ℕ) (s off:Finset E) (v:E→E)
    (dis:Disjoint s off) (sub:V≤PadeRank.box E b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r)
    (G:Pade.Row E) (gp:G.primitive) (a:ℕ) (ga:G.graphDegree=a) (ap:1≤a)
    (hits:∀ y∈s,G.err v y=0) (misses:∀ y∈off,G.err v y≠0) (kr:k≤r) :
    finrank E V ≤ bill b j k r s.card off.card a := by
  let t:=clipped b j k r s.card off.card a
  have tk:t≤k:=min_le_left _ _
  have tj:t≤j:=le_trans (min_le_right _ _) (min_le_left _ _)
  have tb:t*a≤b:= (Nat.le_div_iff_mul_le ap).mp
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  exact (graph_bound V b j k r s off v dis sub onS onO G gp a ga ap hits misses t tk tj tb).trans
    (Nat.add_le_add (front_le b j k a s.card t tk tj tb ap)
      (tail_le (b-a*t) (j-t) (k-t) r s.card off.card ((Nat.sub_le _ _).trans kr)))

/-- The nonzero quotient can use only the residual seed rectangle. -/
theorem cards {axis u w:Fin 2→ℕ} {long short seed t:ℕ}
    (w_le:∀i,w i≤axis i)
    (slots_eq:rectSlots u w=rectSlots (side long short) (side 0 seed))
    (fit:∀i,t*axis i≤u i) :
    KoalaRect.area (fun i=>u i-t*axis i) ≤ (long+1)*(short+1-t*seed) := by
  have one:(1:Fin 2)≠0:=by decide
  have fits:∀i,t*w i≤u i:=fun i=>(Nat.mul_le_mul_left t (w_le i)).trans (fit i)
  have c:=congrFun slots_eq t
  unfold Koala6978.Band2429.BankNumbers.rectSlots at c
  rw [ite_eq_left fits] at c
  have orient:∀i,t*side 0 seed i≤side long short i:=by
    by_contra nf
    rw [ite_eq_right nf] at c
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) c
  rw [ite_eq_left orient] at c
  have fitS:t*seed≤short:=by simpa [side,one] using orient 1
  simp only [Koala6978.Band2429.BankNumbers.rectArea,side,one,ite_false,ite_true,
    Nat.mul_zero,Nat.sub_zero] at c
  rw [show short+1-t*seed=short-t*seed+1 by omega,←c]
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left t (w_le 0)) _) _)
    (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left t (w_le 1)) _) _)

def price (B J k n o a long short seed:ℕ) : ℕ :=
  let t:=Pade.layers a n B J k
  bill (B+1-t*a) (J+1-t) (k-t) k n o a * ((long+1)*(short+1-t*seed))

theorem mixed {h A W r long short seed:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:r+1<K1.p) (cut:W+2*h*r<s.m*A)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {G:Pade.Row SeedField} (gp:G.primitive) (M:PadeConcentration.Model Crt G) (N:PadeNativeQuotient.Native G)
    (ys os:Finset E) (v:E→E)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ (G.map f).err v y=0)
    (away:∀ y∈os,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ (G.map f).err v y≠0)
    (dis:Disjoint ys os) (ap:1≤G.graphDegree) (many:2*G.graphDegree-1<ys.card) (w:Fin 2→ℕ)
    (w_le:∀i,w i≤PadeNativeQuotient.axis N.poly i)
    (slots_eq:rectSlots U w=rectSlots (side long short) (side 0 seed)) :
    finrank FX (rectEvaluated Crt word s W U) ≤ price s.B s.J (r+1) ys.card os.card G.graphDegree long short seed := by
  classical
  let t:=Pade.layers G.graphDegree ys.card s.B s.J (r+1)
  let V:=residual Crt word s W U N.poly t
  let width:=PadeNativeQuotient.axis N.poly
  obtain ⟨restore,bounds⟩:=residual_caps hp hl Crt word U fits small cut geo pass gp M N ys v sheets many s.B (min_le_left ..)
  let Lm:=Algebra.lmul FX Jet (N.poly^t)
  have inj:Function.Injective Lm:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t N.primitive.ne_zero) eq
  have same:finrank FX (rectEvaluated Crt word s W U)=finrank FX V := by
    rw [←restore]
    exact (Submodule.equivMapOfInjective Lm inj V).finrank_eq.symm
  rw [same]
  by_cases room:∀ i,t*width i≤U i
  · have full (Q) (mem:Q∈V): N.poly^t*Q ∈ rectEvaluated Crt word s W U := by
      rw [←restore]
      exact ⟨Q,mem,rfl⟩
    have sub:=quotientBox V gp N t (s.B+1) (s.J+1)
      (fun Q mem=>PadeBankRank.rows_shape Crt word s W U (Submodule.subset_span ⟨_,full _ mem,rfl⟩))
    have fin:FiniteDimensional E (genericSpan V) := Submodule.finiteDimensional_of_le sub
    have dim:=dimension V (fun i=>U i-t*width i) (by
      intro Q mem nz i
      exact Nat.le_sub_of_add_le ((bounds Q mem nz).2.2.2.1 i)) fin
    have rate:=scalar (genericSpan V) (s.B+1-t*G.graphDegree) (s.J+1-t)
      (r+1-t) (r+1) ys os v dis sub
      (span_order V ys v _ (by
        intro Q mem nz y hy
        obtain ⟨q,hq,onq⟩:=(sheets _ hy).1
        exact (bounds Q mem nz).2.2.2.2 q hq y (v y) onq))
      (span_order V os v _ (by
        intro Q mem nz y hy
        obtain ⟨q,hq,onq⟩:=(away _ hy).1
        have miss:(G.map f).a.eval y*v y≠(G.map f).b.eval y := fun eq=>(away _ hy).2 (sub_eq_zero.mpr eq)
        exact stripOff N t (r+1) Q y (v y) miss
          (TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits small cut
            (KoalaRect.rectEvaluated_le Crt word s W U (full Q mem)) y (v y) onq)))
      (G.map f) ((G.primitive_map f).mpr gp) G.graphDegree (Pade.Row.degree_map _ _) ap
      (fun y hy=>(sheets y hy).2) (fun y hy=>(away y hy).2) (Nat.sub_le _ _)
    exact dim.trans (Nat.mul_le_mul rate (cards w_le slots_eq room))
  · have empty:V=⊥:=le_antisymm (by
      intro Q mem
      by_contra nz
      have n:Q≠0:=nz
      exact room fun i=>(Nat.le_add_left _ _).trans ((bounds Q mem n).2.2.2.1 i)) bot_le
    rw [empty,finrank_bot]
    exact Nat.zero_le _

end
end Research6966.Leaf86
