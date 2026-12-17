import ProximityPrize.SubmissionLower.Peak87

section MergedBand87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {w:Weight} {V:Submodule F (Jets F)} {h k:ℕ} {x r:Shape} {i:Fin 4}

structure Region where
  len:ℕ
  a:ℕ
  b:ℕ
  c:ℕ

structure Encodes (s:Region) (i:Fin 4) (V:Submodule F (Jets F))
    (w:Weight) (h:ℕ):Prop where
  pos:i<2
  limit:∀ e:Peaks V w h,Finsupp.weight w e.val-h-1<s.len ∧ e.val i<s.a ∧ e.val 2<s.b ∧ e.val 3<s.c
  upper:∀ e f:Peaks V w h,Finsupp.weight w e.val-h-1=Finsupp.weight w f.val-h-1 →
    e.val 2=f.val 2 → e.val 3=f.val 3 → ∀ j>i,e.val j=f.val j
  complete:∀ e f:Peaks V w h,Finsupp.weight w e.val-h-1=Finsupp.weight w f.val-h-1 →
    e.val i=f.val i → e.val 2=f.val 2 → e.val 3=f.val 3 → e.val=f.val

def Axis.width (u:Axis):ℕ:=cond (Nat.beq u.gain 0) 0 u.span
def Region.score (s:Region) (p:Plan):ℕ:=
  Nat.max (s.len*p.low.width*s.b*s.c)
    (Nat.max (s.len*s.a*p.two.width*s.c) (s.len*s.a*s.b*p.three.width))

theorem Encodes.budget [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {s:Region} (g:Encodes s i V w h) (supply:Supply D k x V)
    {p:Plan} (yes:p.Valid i k x r) :Count V w h (s.score p):=by
  by_cases ha:Slide D k x w i p.low
  · by_cases hb:Slide D k x w 2 p.two
    · by_cases hc:Slide D k x w 3 p.three
      · exact (no (Plan.chart hht g.pos yes ha hb hc)).elim
      obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.2.1 hc h
      by_cases hz:p.three.gain=0
      · exact (Count.null (van hz)).relax (Nat.zero_le _)
      refine Count.relax ?_ ((le_max_right _ (s.len*s.a*s.b*p.three.width)).trans (le_max_right _ _))
      refine Count.box (fun e=>Finsupp.weight w e-h-1) (fun e=>e i) (fun e=>e 2)
        (fun e=>e 3%p.three.span) ?_ ?_
      · intro e
        have lim:=g.limit e
        refine ⟨lim.1,lim.2.1,lim.2.2.1,?_⟩
        rw [Axis.width,show Nat.beq p.three.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
        exact Nat.mod_lt _ yes.2.2.2.2.1.1
      · intro e f m a b c
        exact g.complete e f m a b (pin e f (by intro j hj;omega) c)

    obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.1 hb h
    by_cases hz:p.two.gain=0
    · exact (Count.null (van hz)).relax (Nat.zero_le _)
    refine Count.relax ?_ ((le_max_left (s.len*s.a*p.two.width*s.c) _).trans (le_max_right _ _))
    refine Count.box (fun e=>Finsupp.weight w e-h-1) (fun e=>e i) (fun e=>e 2%p.two.span)
      (fun e=>e 3) ?_ ?_
    · intro e
      have lim:=g.limit e
      refine ⟨lim.1,lim.2.1,?_,lim.2.2.2⟩
      rw [Axis.width,show Nat.beq p.two.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
      exact Nat.mod_lt _ yes.2.2.2.1.1
    · intro e f m a b c
      have hi:∀ j>(2:Fin 4),e.val j=f.val j:=by
        intro j hj
        rw [show j=3 by omega]
        exact c
      exact g.complete e f m a (pin e f hi b) c
  obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.1 ha h
  by_cases hz:p.low.gain=0
  · exact (Count.null (van hz)).relax (Nat.zero_le _)
  refine Count.relax ?_ (le_max_left (s.len*p.low.width*s.b*s.c) _)
  refine Count.box (fun e=>Finsupp.weight w e-h-1) (fun e=>e i%p.low.span)
    (fun e=>e 2) (fun e=>e 3) ?_ ?_
  · intro e
    have lim:=g.limit e
    refine ⟨lim.1,?_,lim.2.2.1,lim.2.2.2⟩
    rw [Axis.width,show Nat.beq p.low.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
    exact Nat.mod_lt _ yes.2.2.1.1
  · intro e f m a b c
    exact g.complete e f m (pin e f (g.upper e f m b c) a) b c


end
end Koala6979.Part41.Pivot87
end MergedBand87

section MergedTag87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {V:Submodule F (Jets F)}

def bband (u:Shape) (h:ℕ):Region :=
  ⟨u.b-h,u.j+1,u.j/2+1,min u.t (u.j/3)+1⟩
def jband (u:Shape) (h:ℕ):Region :=
  ⟨u.j-h,(u.b-(h+1)/3)+1,u.j/2+1,min u.t (u.j/3)+1⟩
theorem bband_ok (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u):
    Encodes (bband u h) 1 V 1 h:=by
  constructor
  · decide
  · intro e
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wb,bw,jw,bband] at he this ⊢
    omega
  · intro e f _ e2 e3 j hj
    rcases (show j=2 ∨ j=3 by omega) with rfl|rfl <;> assumption
  · intro e f m a b c
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wb,bw] at he hf m
    exact exte (by omega) a b c

theorem jband_ok (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u):
    Encodes (jband u h) 0 V Fin.val h:=by
  constructor
  · decide
  · intro e
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wj,bw,jw,jband] at he this ⊢
    omega
  · intro e f m b c j hj
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wj,jw] at he hf m
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl <;> omega
  · intro e f m a b c
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wj,jw] at he hf m
    exact exte a (by omega) b c

end
end Koala6979.Part41.Pivot87

end MergedTag87
