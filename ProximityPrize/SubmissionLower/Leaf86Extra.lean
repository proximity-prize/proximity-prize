import ProximityPrize.SubmissionLower.Leaf86Step
import ProximityPrize.SubmissionLower.Leaf86Charge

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

open PadeNativeQuotient (axis axis_mul axis_pow axis_le)
open Koala6978.Band2429.BankNumbers (choose_axis rectArea)

def Oriented (U w:Fin 2→ℕ) (long short seed:ℕ) : Prop :=
  (U=side long short ∧ w=side 0 seed) ∨ (U=side short long ∧ w=side seed 0)

theorem Oriented.eq {U w:Fin 2→ℕ} {long short seed:ℕ} (z:Oriented U w long short seed) :
    U 0 + U 1 = long + short ∧ area U=(long+1)*(short+1) ∧
    rectSlots U w=rectSlots (side long short) (side 0 seed) := by
  have one : (1:Fin 2)≠0:=by decide
  rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [area,side,one]
  · refine ⟨by simp [side,one,Nat.add_comm],by simp [area,side,one,Nat.mul_comm],?_⟩
    funext k
    simp [rectSlots,rectArea,Fin.forall_fin_two,side,one,Nat.mul_comm]

theorem choose (P:Jet) (long short sd:ℕ)
    (fits:sd ≤ axis P 0 ∨ sd ≤ axis P 1) :
    ∃ U w: Fin 2→ℕ,Oriented U w long short sd ∧ (∀z,w z≤axis P z) := by
  have one : (1:Fin 2)≠0:=by decide
  rcases fits with h|h
  · exact ⟨side short long,side sd 0,.inr ⟨rfl,rfl⟩,by
      simp [Fin.forall_fin_two,side,one,h]⟩
  · exact ⟨side long short,side 0 sd,.inl ⟨rfl,rfl⟩,by
      simp [Fin.forall_fin_two,side,one,h]⟩

def extraAxis (seed:ℕ) := if seed≤31 then seed+1 else if seed≤35 then seed+2 else seed*6/5

def extras (B J k n a short seed t:ℕ) : ℕ :=
  let d:=n-(2*a-1)
  let W:=B+(a-1)*J
  let room:=1+(450-t)/6
  let need:=(n*k+room*d-W)/d
  min (k-t) (min (J+1-t) (min ((B+1-t*a)/a) (min (1+short/seed-t) (need-t))))

def rent (B J k n o a long short seed t:ℕ) : ℕ :=
  bill (B+1-t*a) (J+1-t) (k-t) k n o a * ((long+1)*(short+1-t*seed))

def fresh (B J k n o a long short seed:ℕ) : ℕ :=
  let t:=Pade.layers a n B J k
  let i:=extras B J k n a short seed t
  let δ:=(J-t)*extraAxis seed
  min (rent B J k n o a long short seed t)
    (front (B+1-t*a) (J+1-t) (k-t) a n i * ((long+1+δ)*(short+1-t*seed+δ)) +
      rent B J k n o a long short seed (t+i))

theorem iterate (P:Jet) (V:Submodule FX Jet) (bound:ℕ→ℕ) (v:ℕ) (s:ℕ)
    (recstep:∀i<s,∀ T:Submodule FX Jet,(∀Q∈T,P^i*Q∈V)→
      ∃ T':Submodule FX Jet, (∀Q∈T',P*Q∈T) ∧ finrank FX T ≤ bound i*v + finrank FX T') :
    ∃ T:Submodule FX Jet, (∀Q∈T,P^s*Q∈V) ∧
      finrank FX V ≤ (∑ i∈range s,bound i)*v + finrank FX T := by
  induction s with
  | zero =>exact ⟨V,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨T,hT,dT⟩:=ih (fun i hi=>recstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨W,hW,dW⟩:=recstep s (Nat.lt_succ_self s) T hT
    refine ⟨W,fun Q mem=>?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact hT _ (hW Q mem)
    · rw [sum_range_succ,Nat.add_mul]
      omega
theorem mixed_fresh {h A W r long short seed:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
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
    (orient:Oriented U w long short seed) (smallAxis:∀z,axis N.poly z≤extraAxis seed) :
    finrank FX (rectEvaluated Crt word s W U) ≤ fresh s.B s.J (r+1) ys.card os.card G.graphDegree long short seed := by
  classical
  let t:=Pade.layers G.graphDegree ys.card s.B s.J (r+1)
  have slot:=orient.eq.2.2
  unfold fresh
  apply le_min
  · exact mixed hp hl Crt word U fits small cut geo pass gp M N ys os v sheets away dis ap many w w_le slot
  let V:=residual Crt word s W U N.poly t
  obtain ⟨restore,_⟩:=residual_caps hp hl Crt word U fits small cut geo pass gp M N ys v sheets many s.B (min_le_left ..)
  let Lm:=Algebra.lmul FX Jet (N.poly^t)
  have inj:Function.Injective Lm:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t N.primitive.ne_zero) eq
  have same:finrank FX (rectEvaluated Crt word s W U)=finrank FX V := by
    rw [←restore]
    exact (Submodule.equivMapOfInjective Lm inj V).finrank_eq.symm
  rw [same]
  let a:=G.graphDegree
  let n:=ys.card
  let k:=r+1
  let b:=s.B+1-t*a
  let j:=s.J+1-t
  let p:=extras s.B s.J k n a short seed t
  let δ:=(s.J-t)*extraAxis seed
  let boxU:=fun z=>U z-t*w z+δ
  let bound:ℕ→ℕ:=fun i=>b-a*i+(a-1)*(j-1-i)-n*(k-t-i)
  have pk:p≤k-t:=min_le_left ..
  have pj:p≤j:=le_trans (min_le_right _ _) (min_le_left _ _)
  have pb:p*a≤b:=(Nat.le_div_iff_mul_le ap).mp
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have full (i:ℕ) (Q:Jet) (mem:N.poly^i*Q∈V) :
      N.poly^(t+i)*Q∈rectEvaluated Crt word s W U := by
    rw [pow_add,mul_assoc,←restore]
    exact ⟨_,mem,rfl⟩
  have axisBound (i:ℕ) (Q:Jet) (mem:N.poly^i*Q∈V) (nz:Q≠0) (z:Fin 2) :
      (t+i)*axis N.poly z+axis Q z≤U z := by
    have wh:=full i Q mem
    have cap:axis (N.poly^(t+i)*Q) z≤U z := (axis_le ..).mpr (fun j l=>KoalaRect.rectEvaluated_axis Crt word wh j l z)
    rwa [axis_mul (pow_ne_zero _ N.primitive.ne_zero) nz,axis_pow N.primitive.ne_zero] at cap
  have null (i:ℕ) (T:Submodule FX Jet) (ta:∀ Q∈T,N.poly^i*Q∈V)
      (no:¬∀z,(t+i)*axis N.poly z≤U z) : finrank FX T=0 := by
    have empty:T=⊥:=le_antisymm (by
      intro Q mem
      by_contra ne
      exact no fun z=>(Nat.le_add_right ..).trans (axisBound i Q (ta _ mem) ne z)) bot_le
    rw [empty,finrank_bot]
  by_cases enough:∀z,(t+0)*axis N.poly z≤U z
  case neg =>
    rw [null 0 V (by simp) enough]
    exact Nat.zero_le _
  have big:area boxU = (long+1+δ)*(short+1-t*seed+δ) := by
    have ws:∀z,t*w z≤U z:=by
      simpa using (fun z=>(Nat.mul_le_mul_left (t+0) (w_le z)).trans (enough z))
    have one:(1:Fin 2)≠0:=by decide
    have alg (le:t*seed≤short):(short-t*seed+δ+1)=short+1-t*seed+δ:=by omega
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have le:t*seed≤short:=by simpa [side,one] using ws 1
      simp only [boxU,area,side,one,ite_true,ite_false,mul_zero,Nat.sub_zero,alg le]
      rw [Nat.add_right_comm long]
    · have le:t*seed≤short:=by simpa [side] using ws 0
      simp only [boxU,area,side,one,ite_true,ite_false,mul_zero,Nat.sub_zero,alg le]
      rw [Nat.add_right_comm long,Nat.mul_comm]
  have sub (i:ℕ) (T:Submodule FX Jet) (ta:∀ Q∈T,N.poly^i*Q∈V) :
      genericSpan T≤PadeRank.box E (s.B+1-(t+i)*a) (s.J+1-(t+i)) :=
    quotientBox T gp N (t+i) (s.B+1) (s.J+1)
      (fun Q mem=>PadeBankRank.rows_shape Crt word s W U (Submodule.subset_span ⟨_,full _ Q (ta Q mem),rfl⟩))
  have onS (i:ℕ) (T:Submodule FX Jet) (ta:∀ Q∈T,N.poly^i*Q∈V) :
      ∀Q∈genericSpan T,∀ y∈ys,Q∈TerminalProjection.fibrePoint y (v y)^(k-(t+i)) := by
    apply span_order
    intro Q mem _ y hy
    obtain ⟨q,hq,onq⟩:=(sheets _ hy).1
    have whole:=TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits small cut
      (KoalaRect.rectEvaluated_le Crt word s W U (full i Q (ta Q mem)))
    exact N.remaining_order gp (t+i) k rfl whole y (v y) onq
  have take (i:ℕ) (hi:i<p) (T:Submodule FX Jet) (ta:∀ Q∈T,N.poly^i*Q∈V) :
      ∃ T':Submodule FX Jet,(∀Q∈T',N.poly*Q∈T) ∧
        finrank FX T≤bound i*area boxU + finrank FX T' := by
    by_cases fin:FiniteDimensional FX ↥T
    · have bp:0<b-a*i:=Nat.sub_pos_of_lt (by
        rw [Nat.mul_comm]
        exact (Nat.mul_lt_mul_of_pos_right hi ap).trans_le pb)
      have jp:0<j-i:=Nat.sub_pos_of_lt (hi.trans_le pj)
      have hs:=sub i T ta
      have hc:=onS i T ta
      rw [Nat.add_mul,Nat.mul_comm i a,←Nat.sub_sub,←Nat.sub_sub] at hs
      rw [←Nat.sub_sub] at hc
      have width:∀Q∈T,Q≠0→∀z,axis Q z+(j-i-1)*axis N.poly z≤boxU z := by
        intro Q mem nz z
        have l:=axisBound i Q (ta Q mem) nz z
        have le:t*w z≤(t+i)*axis N.poly z:=Nat.mul_le_mul (Nat.le_add_right ..) (w_le z)
        have jj:j-i-1≤s.J-t:=by dsimp [j];omega
        have d: (j-i-1)*axis N.poly z≤δ:=Nat.mul_le_mul jj (smallAxis z)
        dsimp [boxU];omega
      have peeled:=Step.peel N gp (b-a*i) (j-i) (k-t-i) bp jp ys v (fun y hy=>(sheets _ hy).2)
        T hs hc boxU width
      rw [Nat.sub_right_comm j i 1] at peeled
      exact peeled
    · rw [Module.finrank_of_not_finite fin]
      exact ⟨⊥,by simp,Nat.zero_le _⟩
  obtain ⟨T,ta,amount⟩:=iterate N.poly V bound (area boxU) p take
  rw [big] at amount
  apply amount.trans
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (front_le b j (k-t) a n p pk pj pb ap)) ?_
  by_cases room:∀z,(t+p)*axis N.poly z≤U z
  · have d:=sub p T ta
    have fin:FiniteDimensional E (genericSpan T):=Submodule.finiteDimensional_of_le d
    have dim:=dimension T (fun z=>U z-(t+p)*axis N.poly z) (by
      intro Q mem nz z
      exact Nat.le_sub_of_add_le' (axisBound p Q (ta Q mem) nz z)) fin
    have rate:=scalar (genericSpan T) _ _ (k-(t+p)) k ys os v dis d (onS p T ta)
      (span_order T os v _ (by
        intro Q mem _ y hy
        obtain ⟨q,hq,onq⟩:=(away _ hy).1
        have miss:(G.map f).a.eval y*v y≠(G.map f).b.eval y := fun eq=>(away _ hy).2 (sub_eq_zero.mpr eq)
        exact stripOff N (t+p) k Q y (v y) miss
          (TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits small cut
            (KoalaRect.rectEvaluated_le Crt word s W U (full p Q (ta Q mem))) y (v y) onq)))
      (G.map f) ((G.primitive_map f).mpr gp) a (Pade.Row.degree_map _ _) ap
      (fun y hy=>(sheets y hy).2) (fun y hy=>(away y hy).2) (Nat.sub_le _ _)
    exact dim.trans (Nat.mul_le_mul rate (cards w_le slot room))
  · rw [null p T ta room]
    exact Nat.zero_le _

end
end Research6966.Leaf86
