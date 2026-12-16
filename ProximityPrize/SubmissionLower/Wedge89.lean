import ProximityPrize.SubmissionLower.Gain87
/-! Pairwise support counting in tilted bands.
For each fixed third coordinate the two possible remaining axis counts
obey a linear inequality. We sum that inequality before rounding. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}
variable {w:Weight} {V:Submodule F (Jets F)} {h k:ℕ} {x r:Shape} {i:Fin 4}

def slant (n M u d:ℕ):ℕ:=(n*(Nat.max M (u*(n-1))) - u*(n*(n-1)/2))/d

private theorem strips (n M u d:ℕ) (hd:0<d):
    (∑ i:Fin n, (M-u*i.val)/d) ≤ slant n M u d :=by
  rw [Fin.sum_univ_eq_sum_range (fun i=>(M-u*i)/d)]
  unfold slant
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Finset.sum_mul,←Finset.sum_range_id,Finset.mul_sum]
  suffices hh: (∑ i∈range n,(M-u*i)/d*d) + (∑i∈range n,u*i) ≤ n*Nat.max M (u*(n-1)) by omega
  rw [←sum_add_distrib]
  calc
    _ ≤ ∑_∈range n,Nat.max M (u*(n-1)):=by
      refine sum_le_sum fun i hi=>?_
      have h1:=Nat.div_mul_le_self (M-u*i) d
      have h2:=Nat.mul_le_mul_left u (show i≤n-1 by have:=mem_range.mp hi;omega)
      unfold Nat.max;omega
    _ = _ :=by simp

theorem Count.tilt {m n o M u d:ℕ} (a b c t:Exp→ℕ)
    (hd:0<d) (bound:∀ e:Peaks V w h,a e<m ∧ b e<n ∧ c e<o ∧ d*(t e+1)+u*c e ≤ M)
    (inj:∀ e f:Peaks V w h,a e=a f→b e=b f→c e=c f→t e=t f→e.val=f.val):
    Count V w h (m*n*slant o M u d):=by
  let L:=Σ j:Fin o, Fin ((M-u*j.val)/d)
  have hc:Fintype.card L ≤ slant o M u d:=by
    simp only [L,Fintype.card_sigma,Fintype.card_fin]
    exact strips _ _ _ _ hd
  have ht (e:Peaks V w h) :t e<(M-u*c e)/d:=by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.succ_eq_add_one]
    have :=(bound e).2.2.2
    omega
  let code (e:Peaks V w h) : Fin m × Fin n × L :=
    (⟨a e,(bound e).1⟩,⟨b e,(bound e).2.1⟩,⟨⟨c e,(bound e).2.2.1⟩,⟨t e,ht e⟩⟩)
  refine ⟨_,inferInstance,?_,code,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,←mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  intro e f hf
  apply Subtype.ext
  exact inj e f (congrArg (fun z=>z.1.val) hf) (congrArg (fun z=>z.2.1.val) hf)
    (congrArg (fun z=>z.2.2.1.val) hf) (congrArg (fun z=>z.2.2.2.val) hf)

def zmax (x:Shape) := Nat.min x.t (x.j/3)+1
def bi (x:Shape) (d:ℕ):= slant (zmax x) (x.j+d) 3 d
def jtwo (x:Shape) (h:ℕ):=slant (zmax x) (2*x.b+zmax x-h) 1 2
def jthree (x:Shape) (h:ℕ):=slant (x.j/2+1) (3*x.b+2-h) 1 3

def c3 (x:Shape):=slant (x.j/2+1) (x.j+1) 2 1
def Bsum (x:Shape) (h:ℕ) (p:Plan):ℕ :=
  Nat.max ((x.b-h)*p.three.width*c3 x) (Nat.max ((x.b-h)*p.low.width*bi x 2) ((x.b-h)*p.two.width*bi x 1))

def Jsum (x:Shape) (h:ℕ) (p:Plan):ℕ :=
  Nat.max ((x.j-h)*p.two.width*jtwo x h) ((x.j-h)*p.three.width*jthree x h)

theorem triB [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u)
    (supply:Supply D k x V) {p:Plan} (yes:p.Valid 1 k x r) :
    Count V 1 h (Bsum u h p):=by
  have g:=bband_ok u h bound
  have pts (e:Peaks V 1 h) :Finsupp.weight 1 e.val-h-1<u.b-h ∧ e.val 3<zmax u ∧
      e.val 1+2*e.val 2+3*e.val 3≤u.j:=by
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wb,bw,jw,zmax] at he this ⊢
    unfold Nat.min;omega
  by_cases ha:Slide D k x 1 1 p.low
  · by_cases hb:Slide D k x 1 2 p.two
    · by_cases hh:Slide D k x 1 3 p.three
      · exact (no (Plan.chart hht g.pos yes ha hb hh)).elim
      obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.2.1 hh h
      by_cases hz:p.three.gain=0
      · exact (Count.null (van hz)).relax (Nat.zero_le _)
      unfold Bsum
      refine Count.relax ?_ (le_max_left _ _)
      refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 3%p.three.span)
        (fun e=>e 2) (fun e=>e 1) (by decide:0<1) ?_ ?_
      · intro e
        have lim:=pts e
        refine ⟨lim.1,?_,by omega,by omega⟩
        rw [Axis.width,show Nat.beq p.three.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
        exact Nat.mod_lt _ yes.2.2.2.2.1.1
      · intro e f m a b c
        exact g.complete e f m c b (pin e f (by intro j hj;omega) a)
    obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.1 hb h
    by_cases hz:p.two.gain=0
    · exact (Count.null (van hz)).relax (Nat.zero_le _)
    unfold Bsum
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 2%p.two.span)
      (fun e=>e 3) (fun e=>e 1) (by decide:0<1) ?_ ?_
    · intro e
      have lim:=pts e
      refine ⟨lim.1,?_,lim.2.1,by omega⟩
      rw [Axis.width,show Nat.beq p.two.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
      exact Nat.mod_lt _ yes.2.2.2.1.1
    · intro e f m a b c
      have hi:∀ j>(2:Fin 4),e.val j=f.val j:=by
        intro j hj
        rw [show j=3 by omega]
        exact b
      exact g.complete e f m c (pin e f hi a) b
  obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.1 ha h
  by_cases hz:p.low.gain=0
  · exact (Count.null (van hz)).relax (Nat.zero_le _)
  unfold Bsum
  refine Count.relax ?_ (le_max_right _ _)
  refine Count.relax ?_ (le_max_left _ _)
  refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 1%p.low.span)
    (fun e=>e 3) (fun e=>e 2) (by decide:0<2) ?_ ?_
  · intro e
    have lim:=pts e
    refine ⟨lim.1,?_,lim.2.1,by omega⟩
    rw [Axis.width,show Nat.beq p.low.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
    exact Nat.mod_lt _ yes.2.2.1.1
  · intro e f m a b c
    exact g.complete e f m (pin e f (g.upper e f m c b) a) c b

theorem triJ [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u)
    (supply:Supply D k x V) {p:Plan} (yes:p.Valid 0 k x r) (hc:p.low.gain=0) :
    Count V Fin.val h (Jsum u h p):=by
  have g:=jband_ok u h bound
  have pts (e:Peaks V Fin.val h) :
      Finsupp.weight Fin.val e.val-h-1<u.j-h ∧ e.val 3<zmax u ∧ e.val 2<u.j/2+1 ∧
      2*(e.val 0+1)+(zmax u-1-e.val 3)≤2*u.b+zmax u-h ∧
      3*(e.val 0+1)+e.val 2≤3*u.b+2-h:=by
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wj,bw,jw,zmax] at he this ⊢
    unfold Nat.min;omega
  by_cases ha:Slide D k x Fin.val 0 p.low
  case neg => exact (Count.null ((supply.pin yes.2.1 yes.2.2.1 ha h).1 hc)).relax (Nat.zero_le _)
  by_cases hb:Slide D k x Fin.val 2 p.two
  · by_cases hh:Slide D k x Fin.val 3 p.three
    · exact (no (Plan.chart hht g.pos yes ha hb hh)).elim
    obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.2.1 hh h
    by_cases hz:p.three.gain=0
    · exact (Count.null (van hz)).relax (Nat.zero_le _)
    unfold Jsum
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.tilt (fun e=>Finsupp.weight Fin.val e-h-1) (fun e=>e 3%p.three.span)
      (fun e=>e 2) (fun e=>e 0) (by decide:0<3) ?_ ?_
    · intro e
      have lim:=pts e
      refine ⟨lim.1,?_,lim.2.2.1,by simpa using lim.2.2.2.2⟩
      rw [Axis.width,show Nat.beq p.three.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
      exact Nat.mod_lt _ yes.2.2.2.2.1.1
    · intro e f m a b c
      exact g.complete e f m c b (pin e f (by intro j hj;omega) a)
  obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.1 hb h
  by_cases hz:p.two.gain=0
  · exact (Count.null (van hz)).relax (Nat.zero_le _)
  unfold Jsum
  refine Count.relax ?_ (le_max_left _ _)
  refine Count.tilt (fun e=>Finsupp.weight Fin.val e-h-1) (fun e=>e 2%p.two.span)
    (fun e=>zmax u-1-e 3) (fun e=>e 0) (by decide:0<2) ?_ ?_
  · intro e
    have lim:=pts e
    refine ⟨lim.1,?_,by omega,by simpa using lim.2.2.2.1⟩
    rw [Axis.width,show Nat.beq p.two.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
    exact Nat.mod_lt _ yes.2.2.2.1.1
  · intro e f m a b c
    have ht:e.val 3=f.val 3:=by have:=pts e;have:=pts f;omega
    have hi:∀ j>(2:Fin 4),e.val j=f.val j:=by
      intro j hj
      rw [show j=3 by omega]
      exact ht
    exact g.complete e f m c (pin e f hi a) ht

end
end Koala6979.Part41.Pivot87

