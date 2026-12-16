import ProximityPrize.SubmissionLower.Layer89Axis
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)}  {q:ℕ}

namespace Ax
open Koala6978.ShaveS2Core
variable {k:Fin 2}
def AllPaid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 2) (P:Jet) (I:Ideal Ambient) (q:ℕ):Prop :=
  ∀ f:Jet, Irreducible f → f∣P → toJet f∈I → Paid S t k q f

theorem aggregate (liv:Live S) (nz:P≠0) (w:Ideal Ambient→ℕ)
    (pay:∀I∈S,AllPaid S t k P I (w I))
    (a:Ideal Ambient→ℕ) (sm:∀I∈S,a I<K1.p) (on:∀I∈S,orderOn I P (a I)):
    (∑ I∈S, w I*a I*axisLength k I)≤fee t k P:=by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have leaf (f:Jet) (ir:Irreducible f) (dvd:f∣P) (m:Ideal Ambient→ℕ)
      (ord:∀I∈S,orderOn I f (m I)):
      (∑ I∈S,w I*m I*axisLength k I)≤fee t k f:=by
    let T:=S.filter fun I=>0<m I
    by_cases ne:T.Nonempty
    · obtain ⟨J,hJ,hmax⟩:=exists_max_image T w ne
      obtain ⟨hj,pj⟩:=mem_filter.mp hJ
      obtain ⟨act,du⟩:=liv J hj
      have price:=pay J hj f ir dvd (on_mem act du pj (ord J hj)) m ord
      refine le_trans (sum_le_sum ?_) price
      intro I hi
      by_cases mm:0<m I
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hmax I (mem_filter.mpr ⟨hi,mm⟩)))
      · simp [Nat.eq_zero_of_not_pos mm]
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      refine sum_eq_zero fun I hi=>?_
      have z:m I=0:=Nat.eq_zero_of_not_pos fun p=>ne ⟨I,mem_filter.mpr ⟨hi,p⟩⟩
      simp [z]
  have claim (Q:Jet) (dvd:Q∣P) (m:Ideal Ambient→ℕ) (hm:∀I∈S,m I<K1.p)
      (ord:∀I∈S,orderOn I Q (m I)):
      (∑ I∈S,w I*m I*axisLength k I)≤fee t k Q:=by
    induction Q using UniqueFactorizationMonoid.induction_on_prime generalizing m with
    | h₁=>exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu=>
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      refine sum_eq_zero fun I hi=>?_
      have z:m I=0:=by
        obtain ⟨act,du⟩:=liv I hi
        by_contra! h
        have hx:=on_mem act du (Nat.pos_of_ne_zero h) (ord I hi)
        exact act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (hu.map toJet))
      simp [z]
    | h₃ Q f nq pf ih=>
      have spl (I:Ideal Ambient) : ∃ b c:ℕ, I∈S→b+c=m I∧orderOn I f b∧orderOn I Q c:=by
        by_cases hi:I∈S
        · obtain ⟨act,du⟩:=liv I hi
          let _:=act.prime
          obtain ⟨b,c,h⟩:=Aux88.distribute act du f Q (m I) (hm I hi) (ord I hi)
          exact ⟨b,c,fun _=>h⟩
        · exact ⟨0,0,fun h=>False.elim (hi h)⟩
      choose b c h using spl
      have pr:=leaf f pf.irreducible ((dvd_mul_right f Q).trans dvd) b (fun I hi=>(h I hi).2.1)
      have recu:=ih ((dvd_mul_left Q f).trans dvd) c
        (fun I hi=>by have:=hm I hi;have:=(h I hi).1;omega) (fun I hi=>(h I hi).2.2)
      rw [fee_add pf.ne_zero nq]
      refine le_trans (le_of_eq ?_) (Nat.add_le_add pr recu)
      rw [←sum_add_distrib]
      exact sum_congr rfl fun I hi=>by rw [←(h I hi).1,mul_add,add_mul]
  exact claim P (dvd_refl _) a sm on


def Bound (S:Finset (Ideal Ambient)) (P:Jet) (t:Shape) (k:Fin 2) (q L:ℕ):Prop :=
  ∃ G:Jet,G∣P ∧ fee t k G≤L ∧ ∀ I∈S, ¬AllPaid S t k P I q → toJet G∈I
theorem priced (liv:Live S) (nz:P≠0) (sx:wid P k≤s.U) (sj:P.natDegree≤s.J)
    (m r N:ℕ) (T:Scale) (sm:m<K1.p)
    (on:∀I∈S,orderOn I P m)
    (first:∀I∈S,AllPaid S t k P I r)
    (bounds:∀h∈T.2.2,T.1≤h.2.1*h.1 ∧ Bound S P t k h.1 h.2.2)
    (cheap:Costed m r (s.U*t.J+t.U*s.J) N T):(∑I∈S,axisLength k I) ≤ N:=by
  let C:=insert r (T.2.2.map Prod.fst).toFinset
  let d (I:Ideal Ambient):=C.filter (AllPaid S t k P I)
  have ex (I:Ideal Ambient):∃ w:ℕ, I∈S→ r≤w ∧ AllPaid S t k P I w ∧
      ∀h∈T.2.2,w<h.1→¬AllPaid S t k P I h.1:=by
    by_cases hi:I∈S
    · have h:(d I).Nonempty:=⟨r,mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩⟩
      refine ⟨(d I).max' h,fun _=>⟨le_max' _ _ (mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩),
        (mem_filter.mp (max'_mem _ h)).2,?_⟩⟩
      intro v hv gt hv'
      exact gt.not_ge (le_max' _ _ (mem_filter.mpr
        ⟨mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)),hv'⟩))
    · exact ⟨0,fun h=>False.elim (hi h)⟩
  choose w hw using ex
  have pay:=fun I hi=>(hw I hi).2.1
  have main:=(aggregate liv nz w pay (fun _=>m) (fun _ _=>sm) on).trans (show fee t k P≤s.U*t.J+t.U*s.J from
    Nat.add_le_add (Nat.mul_le_mul_right _ sx) (Nat.mul_le_mul_left _ sj))
  have side (h:Rate) (hh:h∈T.2.2):
      T.1≤h.2.1*h.1∧(∑I∈S,if w I<h.1 then w I*axisLength k I else 0)≤h.2.2:=by
    obtain ⟨eq,G,dvd,fee',sub⟩:=bounds h hh
    have gn:=ne_zero_of_dvd_ne_zero nz dvd
    let a (I:Ideal Ambient):ℕ:=if w I<h.1 then 1 else 0
    have cut:∀ I∈S,orderOn I G (a I):=by
      intro I hi
      obtain ⟨act,du⟩:=liv I hi
      refine ⟨1,act.prime.one_notMem,Ideal.mem_sup_left ?_⟩
      rw [one_mul]
      unfold a
      split
      next small=>rw [pow_one];exact sub I hi ((hw I hi).2.2 h hh small)
      next=>simp
    have ag:=aggregate liv gn w
      (k:=k) (fun I hi f ir d on'=>pay I hi f ir (d.trans dvd) on') a
      (fun I _=>by unfold a;split <;>decide) cut
    refine ⟨eq,le_trans (le_of_eq ?_) (ag.trans fee')⟩
    refine sum_congr rfl fun I _=>?_
    simp only [a]
    split <;>simp
  exact telescope (fun I=>axisLength k I) w m r N _ T (fun I hi=>(hw I hi).1) main side cheap



end Ax
end Layer89
end
