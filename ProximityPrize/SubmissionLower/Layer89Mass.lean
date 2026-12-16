import ProximityPrize.SubmissionLower.Layer89Weighted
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
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
noncomputable def fee (t:Shape) (k:Fin 4) (f:Jet):ℕ:=pairCap (ownShape f) t k

theorem fee_add (jt:t.J≤t.B) (nz:P≠0) (nz':Q≠0):
    fee t k (P*Q)=fee t k P+fee t k Q:=by
  have eq (s:Shape):pairCap s t 0=s.B*t.J+(t.B-t.J)*s.J := by
    change s.B*t.J+t.B*s.J-s.J*t.J=_
    rw [Nat.sub_mul,mul_comm s.J t.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jt)]
  fin_cases k
  · change pairCap _ _ 0=fee t 0 P+fee t 0 Q
    rw [eq,show fee t 0 P= _ from eq _,show fee t 0 Q=_ from eq _]
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.J + t.U*(ownShape (P*Q)).J = 
      ((ownShape P).U*t.J + t.U*(ownShape P).J) + ((ownShape Q).U*t.J + t.U*(ownShape Q).J)
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.B + t.U*(ownShape (P*Q)).B = 
      ((ownShape P).U*t.B + t.U*(ownShape P).B) + ((ownShape Q).U*t.B + t.U*(ownShape Q).B)
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.U=(ownShape P).U*t.U+(ownShape Q).U*t.U
    simp only [ownShape,factorDegree_add nz nz',add_mul]

theorem fee_le (jt:t.J≤t.B) (cap:RowCaps P s) :
    fee t k P ≤ pairCap s t k:=by
  have hb:(ownShape P).B≤s.B:=(caps_iff ..).mp cap 0
  have hj:(ownShape P).J≤s.J:=(caps_iff ..).mp cap 1
  have hu:(ownShape P).U≤s.U:=(caps_iff ..).mp cap 2
  have eq (s:Shape):pairCap s t 0=s.B*t.J+(t.B-t.J)*s.J := by
    change s.B*t.J+t.B*s.J-s.J*t.J=_
    rw [Nat.sub_mul,mul_comm s.J t.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jt)]
  unfold fee
  fin_cases k
  · change pairCap _ _ 0 ≤ pairCap _ _ 0
    rw [eq,eq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ hj)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ hj)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ hb)
  · exact Nat.mul_le_mul_right _ hu

def AllPaid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 4) (P:Jet) (I:Ideal Ambient) (q:ℕ):Prop :=
  ∀ f:Jet, Irreducible f → f∣P → toJet f∈I → Paid S t k q f

theorem aggregate (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (w:Ideal Ambient→ℕ)
    (pay:∀I∈S,AllPaid S t k P I (w I))
    (a:Ideal Ambient→ℕ) (sm:∀I∈S,a I<K1.p) (on:∀I∈S,orderOn I P (a I)):
    (∑ I∈S, w I*a I*sectionDegree I k)≤fee t k P:=by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have leaf (f:Jet) (ir:Irreducible f) (dvd:f∣P) (m:Ideal Ambient→ℕ)
      (ord:∀I∈S,orderOn I f (m I)):
      (∑ I∈S,w I*m I*sectionDegree I k)≤fee t k f:=by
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
      (∑ I∈S,w I*m I*sectionDegree I k)≤fee t k Q:=by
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
      rw [fee_add jt pf.ne_zero nq]
      refine le_trans (le_of_eq ?_) (Nat.add_le_add pr recu)
      rw [←sum_add_distrib]
      exact sum_congr rfl fun I hi=>by rw [←(h I hi).1,mul_add,add_mul]
  exact claim P (dvd_refl _) a sm on

end Layer89
end
