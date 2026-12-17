import ProximityPrize.SubmissionLower.Layer89Data
import ProximityPrize.SubmissionLower.Axis82

set_option autoImplicit false
section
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
open Koala6978.ShaveS2Weighted
open Research6966
variable {k:Fin 2}

def wid (P:Jet) (i:Fin 2):ℕ:=(axisRowMap i P).degreeOf 0

def fee (s:Shape) (k:Fin 2) (f:Jet):ℕ:=wid f k*s.J+s.U*f.natDegree

def Fit (P:Jet) (t:Shape) (k:Fin 2):Prop:=
  wid P k≤t.U∧(axisRowMap k P).degreeOf 1≤t.J

theorem upper (P:Jet) (k:Fin 2):wid P k≤PadeNativeQuotient.axis P k:=
  (axisRowMap_caps k P ((PadeNativeQuotient.axis_le ..).mp le_rfl) le_rfl).1
def Paid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 2) (q:ℕ) (f:Jet) : Prop :=
  ∀ a:Ideal Ambient → ℕ, (∀ I∈S,orderOn I f (a I)) →
    (∑ I∈S, q*a I*axisLength k I) ≤ fee t k f

theorem paid_of_cut (liv:Live S) (ir:Irreducible f)
    (div:¬f∣Q) (ct:Fit Q t k) (pq:0<q)
    (hQ:∀I∈S,toJet f ∈ I → orderOn I Q q) : Paid S t k q f := by
  intro a ha
  have cop:K1_14_3_2.ProperPair f Q:=by
    refine ⟨ir.ne_zero,fun h=>div (h ▸ dvd_zero _),?_⟩
    intro D d df dq
    exact div ((d.dvd_symm ir df).trans dq)
  let W:=S.filter fun I=>0<a I
  have restring : (∑ I∈S, q*a I*axisLength k I)=(∑ I∈W,q*a I*axisLength k I):=by
    unfold W
    rw [sum_filter]
    refine sum_congr rfl fun I _=>?_
    split <;>simp_all only [Nat.not_lt, Nat.le_zero, mul_zero,zero_mul]
  rw [restring]
  refine Axis82.varying k _ _ ir.ne_zero (show Q≠0 from fun z=>div (z ▸ dvd_zero _))
    (K1_14_2_2R.toJet_relPrime_of_properPair cop) (le_refl _) (by
      exact (axisRowMap_caps k f ((PadeNativeQuotient.axis_le ..).mp le_rfl) le_rfl).2)
    ct.1 ct.2 W (fun I=>q*a I) (fun I h=>Nat.mul_pos pq (mem_filter.mp h).2) ?_
  intro I h
  obtain ⟨hi,pos⟩:=mem_filter.mp h
  obtain ⟨act,du⟩:=liv I hi
  refine ⟨act,fun _=>?_⟩
  have hin:=on_mem act du pos (ha I hi)
  rw [mul_comm]
  exact cross_loc act du (ha I hi) (hQ I hi hin)

open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
theorem paid_chain (liv:Live S) (comp:∀I∈S,chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    (hj:q≤t.J):
    Paid S t k q f:=by
  intro a ha
  by_cases pos:∃ I∈S,0<a I
  · obtain ⟨I,hi,pa⟩:=pos
    obtain ⟨act,du⟩:=liv I hi
    have h:=ha I hi
    let e:=f.coeff 0
    have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
    have ei:Irreducible e:=by
      have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
      refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
      intro x y he
      exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
    have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact on_mem act du pa h
    have ep:0<e.natDegree:=by
      have hmem:e∈I.comap ordinaryIncl:=he
      have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
      obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
      rw [hg,Ideal.mem_span_singleton] at hmem
      exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
    have be:(ownShape f).B=e.natDegree:=by
      rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
    have bd:0<(ownShape f).B:=be.symm ▸ ep
    have jz:(ownShape f).J=0:=z
    obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
    let u1:Shape:={ownShape f with J:=1}
    have c1:RowCaps f u1:=by
      intro v y hy
      obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
      exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
    have ed:C e ∣ P:=eq.symm ▸ dvd
  
    have hq (L:Ideal Ambient) (hl:L∈S) (on:toJet f∈L) :
        orderOn L (K1_14_3R.chainCutter g) 1:=by
      have hx:=comp L hl e ei ep ed ed ((congrArg (fun u:Jet=> toJet u ∈ L) eq).mpr on) g u clr
      refine ⟨1,(liv L hl).1.prime.one_notMem,?_⟩
      rw [one_mul,pow_one]
      exact Ideal.mem_sup_left hx
    have c0:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
    let sh:Shape:={u1 with U:=wid (K1_14_3R.chainCutter g) k}
    have ct:Fit (K1_14_3R.chainCutter g) sh k:=
      ⟨le_rfl,(axisRowMap_caps k _ ((PadeNativeQuotient.axis_le ..).mp le_rfl)
        ((caps_iff ..).mp c0 1)).2⟩
    rw [eq] at hpair
    have lt:=paid_of_cut (k:=k) liv ir
      (hpair.no_common f ir (dvd_refl f)) ct (Nat.zero_lt_succ 0) hq a ha
    simp only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] at lt
    simp only [mul_assoc,← Finset.mul_sum]
    apply (Nat.mul_le_mul_left q lt).trans
    simp only [fee,sh,u1,z,Nat.mul_zero,Nat.add_zero,mul_one]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hj
  · push Not at pos
    apply le_trans (le_of_eq ?_) (Nat.zero_le _)
    exact sum_eq_zero fun I hi=>by rw [Nat.eq_zero_of_le_zero (pos I hi),mul_zero,zero_mul]

theorem fee_add (nz:P≠0) (nz':Q≠0):
    fee t k (P*Q)=fee t k P+fee t k Q:=by
  unfold fee wid
  rw [map_mul,MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero nz) (axisRowMap_ne_zero nz'),natDegree_mul nz nz']
  ring

end Ax

end Layer89
end
end

section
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
end

section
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

theorem avoid {H:Jet} (safe:NoMovingCommon P H) (ir:Irreducible f) (dvd:f∣P) (us:UsesSeed f)
    (pn:0<f.natDegree):¬ f∣H:=by
  intro div
  obtain ⟨R,rfl⟩:=safe f ir dvd div pn
  obtain ⟨j,i,u⟩:=us
  simp [K1_14_3.fixedEmbedding] at u

namespace Ax
variable {k:Fin 2} {V:Jet→Prop}

def Pass (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 2) (q:ℕ) (V:Jet→Prop):Prop:=
  ∀Q:Jet,V Q→Fit Q t k∧∀I∈S,orderOn I Q q
theorem stage_test_paid (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    (ir:Irreducible f) (dvd:f∣P) (hit:∃I∈S,toJet f∈I) (neg:¬Paid S t k q f):
    UsesSeed f∧0<f.natDegree∧∀Q:Jet,V Q→f∣Q:=by
  obtain ⟨I,hi,on⟩:=hit
  obtain ⟨act,du⟩:=st.live I hi
  have us:=st.seed f ir dvd I hi on
  have jd:=ordinary_pos act ir on
  have all:∀Q:Jet,V Q→f∣Q:=by
    intro Q v
    by_contra nf
    exact neg (paid_of_cut st.live ir nf (test Q v).1 pos (fun I hi _=>(test Q v).2 I hi))
  refine ⟨us,?_,all⟩
  by_contra! hz
  have z:=Nat.eq_zero_of_le_zero hz
  have ls:(ownShape f).B<K1.p:=
    Nat.lt_of_le_of_lt ((caps_iff ..).mp (divisor_caps nz (own_caps P) dvd) 0) st.small
  exact neg (paid_chain st.live st.compat ir dvd z ls small)

theorem stage_first (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    (base:∀ f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→∃Q:Jet,V Q∧¬f∣Q):
    ∀I∈S, AllPaid S t k P I q:=by
  intro I hi f ir dvd on
  by_contra neg
  obtain ⟨us,hp,all⟩:=stage_test_paid st nz pos small test ir dvd ⟨I,hi,on⟩ neg
  obtain ⟨Q,hQ,nQ⟩:=base f ir dvd us hp
  exact nQ (all Q hQ)

theorem stage_step (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    {bag:Stock P} (src:Stage.Test P bag V) {L:ℕ} (limit:∀G:Jet,G∣P→bag.forced G→fee t k G≤L):
    Bound S P t k q L:=by
  obtain ⟨G,dv,fg,maxi⟩:=bag.maximal nz
  refine ⟨G,dv,limit G dv fg,?_⟩
  intro I hi fail
  unfold AllPaid at fail
  push Not at fail
  obtain ⟨f,ir,dvd,on,neg⟩:=fail
  obtain ⟨us,hp,all⟩:=stage_test_paid st nz pos small test ir dvd ⟨I,hi,on⟩ neg
  have fd:=maxi f ir dvd (ordinary_pos (st.live I hi).1 ir on) (src f ir dvd us hp all)
  exact I.mem_of_dvd (map_dvd toJet fd) on


theorem primary (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    {H:Jet} (safe:NoMovingCommon P H) (fit:Fit H t k)
    (pass:∀I∈S,orderOn I H q): ∀I∈S,AllPaid S t k P I q:=by
  apply stage_first st nz pos small (V:=fun Q=>Q=H)
  · rintro Q rfl
    exact ⟨fit,pass⟩
  · intro f ir dv us pn
    exact ⟨H,rfl,avoid safe ir dv us pn⟩

end Ax
end Layer89
end
end

section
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
variable {I:Ideal Ambient} {P Q f:Jet} {s t:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module

structure Tile where
  input:Bank
  q:ℕ
  old:ℕ
  base:Point
  test:Point
  xseed:ℕ
  x:ℕ
  y:ℕ

namespace Tile

abbrev b (w:Tile):=w.input.shape
abbrev gap (w:Tile):=w.q-w.old
abbrev a (w:Tile):=w.test.b+w.base.b
abbrev j (w:Tile):=w.test.j+w.base.j
abbrev sz (w:Tile):=w.test.u+w.base.u
abbrev wt (w:Tile) (r:ℕ):=(131070-r)*w.a
abbrev top (w:Tile) (h:ℕ):=ceiling w.b w.q h
abbrev box (w:Tile) : Shape:=
  ⟨w.b.m,w.b.B-w.gap*w.base.b,w.b.J-w.gap*w.base.j,w.b.U-w.gap*w.base.u⟩
def count (w:Tile) (k:ℕ):ℕ:=
  let d:=k*w.sz+w.gap*w.base.u
  let e:=k*w.xseed
  if d≤w.b.U ∧ d≤w.x+w.y ∧ e≤w.x then
    let s:=w.x+w.y-d
    let c:=min (w.x-e) (s/2)
    area3 (w.b.U-d) c (s-c)
  else 0
variable {w:Tile} {E G:Jet} {i:Fin 2}

private theorem area_balance (u x a b : ℕ) (h:a≤x) :
    area3 u a b ≤ area3 u (min x ((a+b)/2)) (a+b-min x ((a+b)/2)) := by
  let c:=min x ((a+b)/2)
  let d:=a+b-c
  have hc : c≤d := by dsimp [c,d]; omega
  change _ ≤ area3 u c d
  by_cases hab:a≤b
  · have t:=area3_shift u (c-a) a d (by dsimp [c,d];omega)
    rwa [show a+(c-a)=c by dsimp [c];omega, show d+(c-a)=b by dsimp [d,c];omega] at t
  · rw [area3_comm]
    have t:=area3_shift u (c-b) b d (by dsimp [c,d];omega)
    rwa [show b+(c-b)=c by dsimp [c];omega, show d+(c-b)=a by dsimp [d,c];omega] at t


private theorem slots_one (i:Fin 2) (k x' y':ℕ) (g:x'+y'=k*w.sz+w.gap*w.base.u)
    (e:k*w.xseed≤x'):
    slots w.b.U (byAxis i w.x w.y) (x'+y') (byAxis i x' y') 1 ≤ w.count k := by
  unfold slots
  simp only [one_mul]
  split
  · rename_i room
    have ax:x'≤w.x∧y'≤w.y:=by fin_cases i <;>simp [byAxis] at room <;>omega
    unfold count
    simp only [←g]
    rw [ite_eq_left (And.intro room.1 ⟨by omega,by omega⟩)]
    have t:=area_balance (w.b.U-(x'+y')) (w.x-k*w.xseed) (w.x-x') (w.y-y') (by omega)
    rw [show w.x-x'+(w.y-y')=w.x+w.y-(x'+y') by omega] at t
    fin_cases i
    · simpa [area,byAxis] using t
    · rw [area,area3_comm];simpa [byAxis] using t
  · exact Nat.zero_le _

private theorem orient_axis (i:Fin 2) {u v:ℕ} (a:Fin 2→ℕ)
    (b:u≤a 0+a 1) (f:v≤a i) (n:v≤u):
    ∃ r s:ℕ,r+s=u ∧ v≤r ∧ ∀ z,byAxis i r s z≤a z:=by
  refine ⟨min u (a i),u-a i,by omega,by omega,?_⟩
  intro z;fin_cases i <;>fin_cases z <;>simp [byAxis] <;>omega

private theorem cells_one {W k r:ℕ} {a b d:ℕ}
    (ae:k*w.a+w.gap*w.base.b≤a) (be:k*w.j+w.gap*w.base.j≤b)
    (le:k*(w.wt r)≤d):
    cells w.b h W 1 a b d⊆cells w.box h W k w.a w.j (w.wt r):=by
  intro p hp
  unfold cells at hp ⊢
  simp only [one_mul] at hp
  split at hp
  · rename_i room
    dsimp only [box]
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp hp
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left le W)
  · simp at hp

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]


theorem compressed {W k r:ℕ} (hp:0<h) (hl:h≤2703) (toR:h≤r)
    (en:E≠0) (gn:G≠0) (ep:Above w.base (grade E)) (gp:Above w.test (grade G))
    (axisCost:w.xseed≤axis G i) (axisLow:w.xseed≤w.test.u)
    (force:∀P∈rectComplete Crt word w.b W (byAxis i w.x w.y), E^(k+w.gap)*G^k∣centerEval P):
    finrank FX (rectEvaluated Crt word w.b W (byAxis i w.x w.y))≤
      (cells w.box h W k w.a w.j (w.wt r)).card*w.count k:=by
  let L:=E^(k+w.gap)*G^k
  have ln:L≠0:=mul_ne_zero (pow_ne_zero _ en) (pow_ne_zero _ gn)
  simp only [Above,grade] at ep gp
  have add (y z t u:ℕ) (f:y≤t) (d:z≤u):
      k*(z+y)+w.gap*y≤(k+w.gap)*t+k*u:=by
    rw [add_mul,mul_add]
    have:=Nat.mul_le_mul_left k f
    have:=Nat.mul_le_mul_left k d
    have:=Nat.mul_le_mul_left w.gap f
    omega
  have jb:k*w.a+w.gap*w.base.b≤jetDegree L:=by
    unfold L
    rw [jetDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),power_jet en,power_jet gn]
    exact add _ _ _ _ ep.1 gp.1
  have sj:k*w.j+w.gap*w.base.j≤L.natDegree:=by
    unfold L
    rw [natDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),natDegree_pow,natDegree_pow]
    exact add _ _ _ _ ep.2.1 gp.2.1
  have ua:k*w.sz+w.gap*w.base.u≤seedDegree L:=by
    unfold L
    rw [seedDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),power_seed en,power_seed gn]
    exact add _ _ _ _ ep.2.2 gp.2.2
  have wtC:k*(w.wt r)≤(131071-h-1)*jetDegree L:=by
    unfold wt
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by omega:131070-r≤131071-h-1) (le_trans (Nat.le_add_right ..) jb)

  have ax:k*w.xseed≤axis L i:=by
    unfold L
    rw [PadeNativeQuotient.axis_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),PadeNativeQuotient.axis_pow gn]
    exact (Nat.mul_le_mul_left k axisCost).trans (Nat.le_add_left ..)
  have tail:k*w.xseed≤k*w.sz+w.gap*w.base.u:=
    le_trans (Nat.mul_le_mul_left k (le_trans axisLow (Nat.le_add_right ..))) (Nat.le_add_right ..)
  obtain ⟨r,s,rs,dr,ori⟩:=orient_axis i (axis L) (ua.trans (Oct86.seedDegree_le_axis_sum L)) ax tail
  have rank:=Layer89.bank_rank hp (hl.trans (by decide)) Crt word w.b (byAxis i w.x w.y)
    (t:=1) ln (rs.trans_le ua) ori (by rw [pow_one];exact force)
  exact rank.trans (Nat.mul_le_mul (card_le_card (cells_one jb sj wtC)) (slots_one i k r s rs dr))

end Tile

end Layer89
end
end

section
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
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


open K1_14 (shapeSum)
open Research6969.PhysicalWindow.Fast
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowIntervals (bound cutoff debit_le volume_mono)
namespace Tile

def width (w:Tile):=area3 w.b.U w.x w.y
def limit (w:Tile):=w.box.J/w.j
def check (w:Tile) (lo hi:ℕ):Prop :=
  w.width*w.input.base.nodeRows + hi*(w.x+w.y+2)*w.input.base.poleMoment +
    bound w.box agreement (w.q-1) lo hi w.a w.j (w.wt hi) w.limit w.count <
  w.width*volume (w.top hi) w.b.B w.b.J (131071-lo)

def countF (w:Tile) (k:ℕ):ℕ:=
  let z:=Nat.mul w.gap w.base.u
  let d:=Nat.add (Nat.mul k w.sz) z
  let e:=Nat.mul k w.xseed
  cond (Nat.ble d w.b.U && Nat.ble d (Nat.add w.x w.y) && Nat.ble e w.x)
    (let s:=Nat.sub (Nat.add w.x w.y) d
     let c:=mn (Nat.sub w.x e) (Nat.div s 2)
     areaF (Nat.sub w.b.U d) c (Nat.sub s c)) 0

def evalF (w:Tile) (lo hi:ℕ):Bool:=
  let s:=areaF w.b.U w.x w.y
  let r:=Nat.sub w.q 1
  Nat.blt
    (Nat.add (Nat.add (Nat.mul s w.input.base.nodeRows)
      (Nat.mul (Nat.mul hi (Nat.add (Nat.add w.x w.y) 2)) w.input.base.poleMoment))
       (boundG w.countF w.box.m w.box.B w.box.J r lo hi w.a w.j (w.wt hi) w.limit))
    (Nat.mul s (volF (Nat.sub (Nat.mul w.b.m 179497) (Nat.mul (Nat.mul 2 hi) r))
      w.b.B w.b.J (Nat.sub 131071 lo)))

def validate (w:Tile) (last:ℕ):ℕ→List ℕ→Bool
  | lo,[]=>Nat.beq lo (Nat.add last 1)
  | lo,hi::ends=>Nat.ble lo hi && Nat.ble hi last && w.evalF lo hi && w.validate last (Nat.add hi 1) ends

theorem count_eq (w:Tile) (k:ℕ):w.countF k=w.count k:=by
  simp only [countF,count,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq,mn_eq,Bool.and_eq_true,Nat.ble_eq]
  generalize he:(k*w.xseed)=e
  generalize hd:k*w.sz+w.gap*w.base.u=d
  by_cases a:d≤w.b.U <;> by_cases b:d≤w.x+w.y <;> by_cases c:e≤w.x <;>
    simp [a,b,c,Nat.ble_eq] <;> rfl

theorem ok (w:Tile) (lo hi:ℕ) (h:w.evalF lo hi=true) :w.check lo hi:=by
  unfold evalF at h
  dsimp only at h
  rw [Nat.blt_eq,Nat.add_eq,Nat.mul_eq,boundG_eq w.box _ _ (fun j=>count_eq w (j+1)),volF_eq] at h
  exact h

theorem cover {w:Tile} {last first:ℕ} {ends:List ℕ}
    (h:w.validate last first ends=true) :Cover w.check last first ends:=by
  induction ends generalizing first with
  | nil=>simpa [validate,Nat.beq_eq,Cover] using h
  | cons hi ends ih=>
    simp only [validate,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,ok w first hi h.1.2,ih h.2⟩

def margin (w:Tile) (h r:ℕ):Prop :=
  w.width*w.input.base.nodeRows + h*(w.x+w.y+2)*w.input.base.poleMoment +
    (∑ W∈range (w.top h),debitAt w.box h (w.top h) W w.a w.j (w.wt r) w.count) <
  w.width*shapeSum w.b (fun q j=> w.top h+j-q*(131071-h))

theorem gt (w:Tile) {lo hi h:ℕ} (hh:0<h) (hl:lo≤h) (high:h≤hi) (narrow:w.b.J<131071-hi)
    (pos:0<w.j) (cert:w.check lo hi):w.margin h hi:=by
  have n':w.box.J<131071-hi:=(Nat.sub_le ..).trans_lt narrow
  have tail (k:ℕ) (gt:w.limit<k): w.count k=0 ∨ w.box.B<k*w.a ∨ w.box.J<k*w.j:=by
    exact Or.inr (Or.inr ((Nat.div_lt_iff_lt_mul pos).mp gt))
  have pay:=debit_le w.box agreement (w.q-1) lo hi h w.a w.j (w.wt hi) w.limit w.count hh hl high n' tail
  have pole:=Nat.mul_le_mul_right w.input.base.poleMoment (Nat.mul_le_mul_right (w.x+w.y+2) high)
  have cut:cutoff w.b agreement hi (w.q-1)≤cutoff w.b agreement h (w.q-1):=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 high)) _
  have n:=narrow.trans_le (Nat.sub_le_sub_left high 131071)
  have src:=volume_mono w.b cut (Nat.sub_le_sub_left hl _) n
  rw [volume_eq_shapeSum w.b _ _ n] at src
  have agree: shapeSum w.b (fun q j=> w.top h+j-(131071-h)*q)=
      shapeSum w.b (fun q j=>w.top h+j-q*(131071-h)):=by
    simp only [Nat.mul_comm (131071-h)]
  exact ((Nat.add_le_add (Nat.add_le_add_left pole _) pay).trans_lt cert).trans_le
    (Nat.mul_le_mul_left _ (src.trans_eq agree))

variable {w:Tile} {E G:Jet} {i:Fin 2}

def Valid (w:Tile) (ends:List ℕ):Prop :=
  w.x≤w.y∧w.y≤w.b.U∧w.xseed≤w.test.u∧0<w.j∧w.validate 2703 2401 ends=true

instance (w:Tile) (ends:List ℕ):Decidable (w.Valid ends):=by unfold Valid;infer_instance
private theorem as_width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))


theorem reject {ends:List ℕ} (ok:w.Valid ends) (good:P3_7_1.BankOK w.input.base)
    (lo:2401≤h) (hi:h≤2703) (fit:w.input.Fit w.q)
    (en:E≠0) (gn:G≠0) (ep:Above w.base (grade E)) (gp:Above w.test (grade G))
    (axisCost:w.xseed≤axis G i)
    (force:∀ W,W<w.top h→∀P∈rectComplete Crt word w.b W (byAxis i w.x w.y),
      E^(power (w.top h) h W+w.gap)*G^(power (w.top h) h W)∣centerEval P):False:=by
  obtain ⟨xy,yu,au,jp,v⟩:=ok
  obtain ⟨l,r,lh,hr,rl,ck⟩:=covered (cover v) lo hi
  have narrow:w.b.J<131071-r:=fit.1.trans_le (by omega)
  have mar:w.margin h r:=w.gt (by omega) lh hr narrow jp ck
  have hw:=Lower6960.HelperSource.width_at_height w.input.base agreement 2401 h (w.q-1)
    lo (by omega) fit.2.2.2.1 fit.2.2.2.2
  have cap:∀ z,byAxis i w.x w.y z≤w.b.U:=by
    intro z; unfold byAxis;split <;>omega
  have hn:0<w.top h:=(Nat.zero_le _).trans_lt hw
  have floor:=rectRankFloor (by omega:0<h) (show h≤131070 by omega) (by change h<2130706433;omega)
    Crt word w.b (w.top h-1) (byAxis i w.x w.y) cap good.moment.2 (as_width hn hw.le) good.nodes.le good.moment.1
  rw [Nat.sub_add_cancel hn,area_axis,debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (w.top h)):
      finrank FX (rectEvaluated Crt word w.b W (byAxis i w.x w.y))≤
      debitAt w.box h (w.top h) W w.a w.j (w.wt r) w.count:=
    compressed (by omega) hi hr en gn ep gp axisCost au (force W (mem_range.mp hw))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) mar

end Tile

end Layer89
end
end

section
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
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir
open K1_14_2_2_2_1 (seedDegree_mul seedDegree_le)
variable {top W:ℕ} {x:Fin 2→ℕ}

def band (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (Q:Jet):Prop:=
  Q∈rectEvaluated Crt word s (top-1) x

def Force (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (G:Jet):Prop:=
  ∀ (U:Fin 2→ℕ), (∀i,U i≤x i)→ ∀ W, W<top→∀P∈rectComplete Crt word s W U,
    G^power top h W ∣ centerEval P

theorem forced (hp:0<h) (small:s.U<K1.p) (ir:Irreducible f) (us:UsesSeed f)
    (all:∀Q:Jet,band Crt word s top x Q→f∣Q):Force Crt word s top x f:=by
  intro U lim W lt
  apply power_prime hp lt Crt word s U ir us small
  intro Q mem
  apply all
  unfold band
  have sl:rectEvaluated Crt word s (top-1) U≤rectEvaluated Crt word s (top-1) x:=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R hr
    exact ⟨hr.1,fun j u a e nz i=>(hr.2 j u a e nz i).trans (lim i)⟩
  exact sl mem

theorem Force.mul {A B:Jet} (left:Force Crt word s top x A)
    (right:Force Crt word s top x B) (rel:IsRelPrime A B):Force Crt word s top x (A*B):=by
  intro U lim W lt P mem
  rw [mul_pow]
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact rel.pow_left.pow_right.mul_dvd (left U lim W lt P mem) (right U lim W lt P mem)

def moving (P:Jet) (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ):Stock P where
  forced G:=Force Crt word s top x G ∧ (G=1∨(G≠0 ∧ 0<G.natDegree ∧ 0<seedDegree G))
  unit:=⟨fun _ _ _ _ _ _=>by simp,Or.inl rfl⟩
  join:=by
    let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
    let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
    intro G f gd fd ir nf gf ff
    have cp:IsRelPrime G f:=(ir.isRelPrime_iff_not_dvd.mpr nf).symm
    refine ⟨gf.1.mul ff.1 cp,Or.inr ?_⟩
    obtain ⟨fn,sl,sd⟩:=ff.2.resolve_left (fun e=>ir.not_isUnit (e ▸ isUnit_one))
    have gn:G≠0:=fun e=>nf (e ▸ dvd_zero _)
    rw [natDegree_mul gn fn,seedDegree_mul gn fn]
    exact ⟨mul_ne_zero gn fn,by omega,by omega⟩

theorem moving_test (hp:0<h) (small:s.U<K1.p):
    Stage.Test P (moving P Crt word s top x) (band Crt word s top x):=by
  intro f ir fd us sl all
  refine ⟨forced hp small ir us all,Or.inr ⟨ir.ne_zero,sl,?_⟩⟩
  obtain ⟨j,i,ne⟩:=us
  exact ne.trans_le ((seedDegree_le ..).mp le_rfl j i)


theorem power_add {top n h z W:ℕ} (pos:0<h)
    (room:2*h*z≤n) (wt:W<top) (eq:top=n-2*h*z):
    power n h W=power top h W+z:=by
  unfold power
  have hn:n-1-W=top-1-W+2*h*z:=by omega
  rw [hn,Nat.add_mul_div_left _ _ (by omega:0<2*h),add_assoc]

theorem same {s:Shape} {q r:ℕ} (pos:0<h) (rh:1≤r) (low:r≤q)
    (lt:W<ceiling s q h):
    power (ceiling s r h) h W=power (ceiling s q h) h W + (q-r):=by
  have key:2*h*(q-1)=2*h*(r-1)+2*h*(q-r):=by
    rw [←Nat.mul_add,show r-1+(q-r)=q-1 by omega]
  have eq:ceiling s q h=ceiling s r h-2*h*(q-r):=by
    unfold ceiling cutoffCount
    rw [key,Nat.sub_sub]
  exact power_add pos (by omega) lt eq

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ}
structure Given (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (e:Point) (E:Jet) :Prop where
  good:P3_7_1.BankOK u.base
  lo:2401≤h
  hi:h≤2703
  old:0<q0
  en:E≠0
  rel:IsRelPrime E P
  bound:Above e (grade E)
  base:Force Crt word u.shape (ceiling u.shape q0 h) x E

theorem Given.block (a:Given P Crt word u x q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) x G)
    {i:Fin 2} {l s:ℕ} {ends:List ℕ}
    (bud:∀ z,byAxis i l s z≤x z)
    (test:Tile.Valid ⟨u,q,q0,e,g,v,l,s⟩ ends)
    (gp:Above g (grade G)) (ax:v≤axis G i):False:=by
  apply Tile.reject test a.good a.lo a.hi fit a.en gn a.bound gp ax
    (Crt:=Crt) (word:=word)
  intro W iw R mem
  change W<ceiling u.shape q h at iw
  have above:W<ceiling u.shape q0 h:=iw.trans_le
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right low 1)) _)
  have oldproof:=a.base _ bud W above R mem
  rw [same (by have:=a.lo;omega) a.old low iw] at oldproof
  have cp:IsRelPrime E G:=fun f d h=>a.rel d (h.trans dv)
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact cp.pow_left.pow_right.mul_dvd oldproof (force _ bud W iw R mem)

end Dir
end Layer89
end
end

section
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
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir
structure Entry where
  cut:Point
  seen:Point
  xs:ℕ
  l:ℕ
  s:ℕ
  ends:List ℕ

abbrev Entry.tile (u:Bank) (q r:ℕ) (p:Entry) : Tile:=
  ⟨u,q,r,p.cut,p.seen,p.xs,p.l,p.s⟩

def Entry.Valid (u:Bank) (sideX q r:ℕ) (p:Entry):Prop:=
  p.l≤sideX ∧ p.s≤u.side ∧ (p.tile u q r).Valid p.ends
instance (u:Bank) (sideX q r:ℕ) (p:Entry):Decidable (Entry.Valid u sideX q r p):=by
  unfold Entry.Valid
  infer_instance

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem hit (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side) G)
    {p:Entry}
    (valid:Entry.Valid u sideX q q0 p)
    (ec:Above p.cut e) (gc:Above p.seen (grade G)) (ax:p.xs≤axis G i):False:=by
  have sm:Given P Crt word u (byAxis i sideX u.side) q0 p.cut E:=
    {a with bound:=⟨ec.1.trans a.bound.1,ec.2.1.trans a.bound.2.1,ec.2.2.trans a.bound.2.2⟩}
  apply sm.block low fit dv gn force _ valid.2.2 gc ax
  intro z; unfold byAxis;split
  · exact valid.1
  · exact valid.2.1

def Entries (u:Bank) (sideX q r:ℕ) (ps:List Entry):Prop:=∀p∈ps,Entry.Valid u sideX q r p
instance (u:Bank) (sideX q r:ℕ) (ps:List Entry):Decidable (Entries u sideX q r ps):=by
  unfold Entries;infer_instance

def Guard (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<D∧L<sideX*D∧∀ d∈List.range D,∃p∈ps,Above p.cut e∧p.seen.b≤d+1∧p.seen.j≤d+1∧
    (p.seen.u=0 ∨ (p.seen.u-1)*u.shape.J+sideX*(d+1)≤L)

instance (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Decidable (Guard u sideX L D ps e):=by
  unfold Guard
  infer_instance

theorem upper_seed (G:Jet) (i:Fin 2):axis G i≤seedDegree G:=by
  apply (PadeNativeQuotient.axis_le ..).mpr
  exact fun j p=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans
    ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j p)

theorem Given.axis_fee (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side)).forced G)
    {ps:List Entry} {L D:ℕ}
    (valid:Entries u sideX q q0 ps) (guard:Guard u sideX L D ps e):
    Ax.fee {u.shape with U:=sideX} i G≤L:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,_⟩
  · simp [Ax.fee,Ax.wid]
  obtain ⟨dp,gt,all⟩:=guard
  let d:=min D G.natDegree
  obtain ⟨p,hp,ec,b,j,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))

  rw [show d-1+1=d by unfold d;omega] at b j fu
  have bx:p.seen.b≤jetDegree G:=b.trans ((min_le_right ..).trans (own_J_le_B gn))
  have jx:p.seen.j≤G.natDegree:=j.trans (min_le_right ..)
  have lowx:axis G i < p.seen.u:=by
    by_contra! h
    apply hit a low fit dv gn force (valid p hp) ec ⟨bx,jx,h.trans (upper_seed _ _)⟩
    exact (valid p hp).2.2.2.2.1.trans h
  have bill:=fu.resolve_left (by omega)
  have dsmall:G.natDegree < D:=by
    by_contra! h
    rw [show d=D from min_eq_left h] at bill
    omega
  rw [show d=G.natDegree from min_eq_right dsmall.le] at bill
  have ax:Ax.wid G i≤p.seen.u-1:=(Ax.upper G i).trans (by omega)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right u.shape.J ax) (sideX*G.natDegree)).trans bill

end Dir
end Layer89
end
end

section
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
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir

structure Four where
  x:ℕ
  y:ℕ
  z:ℕ
  w:ℕ
def Four.get (r:Four) : Fin 4→ℕ:=![r.x,r.y,r.z,r.w]

def Within (u:Bank) (r:Four) (a d v:ℕ):Prop :=
  a*u.shape.J+u.shape.B*d-d*u.shape.J≤r.x ∧
  v*u.shape.J+u.shape.U*d≤r.y ∧
  v*u.shape.B+u.shape.U*a≤r.z ∧ v*u.shape.U≤r.w

instance (u:Bank) (r:Four) (a d v:ℕ):Decidable (Within u r a d v):=by
  unfold Within;infer_instance

def Guard4 (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<A ∧ 0<J ∧ J≤A ∧ ∀d∈List.range J, ∀a∈List.range A,
    d≤a → ∃p∈ps,Above p.cut e∧p.seen.b≤a+1∧p.seen.j≤d+1∧
      (p.seen.u≤1 ∨ (a+1<A ∧ d+1<J ∧ Within u r (a+1) (d+1) (p.seen.u-1)))

instance (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):
    Decidable (Guard4 u r A J ps e):=by
  unfold Guard4;infer_instance

def Entries4 (u:Bank) (q r:ℕ) (ps:List Entry):Prop:=
  Entries u u.side q r ps ∧ ∀p∈ps, p.xs≤(p.seen.u+1)/2

instance (u:Bank) (q r:ℕ) (ps:List Entry):Decidable (Entries4 u q r ps):=by
  unfold Entries4;infer_instance

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem Given.four_fee (a:Given P Crt word u (fun _=>u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (fun _=>u.side)).forced G)
    {ps:List Entry} {A J:ℕ} {r:Four}
    (valid:Entries4 u q q0 ps) (guard:Guard4 u r A J ps e):
    fee u.shape k G ≤ r.get k:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,un⟩
  · have jj:=jetDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    have ss:=seedDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    rw [one_mul] at jj ss
    have jz:jetDegree (1:Jet)=0:=by omega
    have sz:seedDegree (1:Jet)=0:=by omega
    fin_cases k <;> simp [fee,pairCap,ownShape,factorDegree,jz,sz]
  obtain ⟨ap,jp,ja,all⟩:=guard
  let d:=min J G.natDegree
  let b:=min A (jetDegree G)
  have bd:G.natDegree≤jetDegree G:=own_J_le_B gn
  have pbd:0<b:=by dsimp [b];omega
  have pd:0<d:=by dsimp [d];omega
  · have db:d≤b:=by dsimp [b,d];omega
    obtain ⟨p,hp,ec,bx,jx,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))
      (b-1) (List.mem_range.mpr (by unfold b;omega)) (by omega)
    rw [show b-1+1=b by omega] at bx fu
    rw [show d-1+1=d by omega] at jx fu
    have ux:seedDegree G < p.seen.u:=by
      by_contra! h
      obtain ⟨i,ax⟩:∃i:Fin 2,p.xs≤axis G i:=by
        have := seedDegree_le_axis_sum G
        have pe:=valid.2 p hp
        by_cases ok:p.xs≤axis G 0
        · exact ⟨0,ok⟩
        · exact ⟨1,by omega⟩
      have xi : (fun _:Fin 2=>u.side)=byAxis i u.side u.side:=by
        ext z; simp [byAxis]
      rw [xi] at force a
      exact hit a low fit dv gn force (valid.1 p hp) ec
        ⟨bx.trans (min_le_right ..),jx.trans (min_le_right ..),h⟩ ax

    obtain ⟨cb,cd,hx,hy,hz,hw⟩:=fu.resolve_left (by omega)
    have rb:b=jetDegree G:=by dsimp [b] at cb ⊢;omega
    have rd:d=G.natDegree:=by dsimp [d] at cd ⊢;omega
    rw [rb] at hx hz
    rw [rd] at hx hy
    have ub:seedDegree G ≤ p.seen.u-1:=by omega
    fin_cases k
    · exact hx
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hy
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hz
    · exact (Nat.mul_le_mul_right _ ub).trans hw

end Dir

end Layer89
end
end

section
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
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir

open Koala6978.ShaveS2Core Koala6978.ShaveS2Weighted
open K1_14_1 (evaluated evaluated_shape)
variable {u:Bank} {x:Fin 2→ℕ} {es:List Point} {H E:Jet} {q0 qm m N sideX:ℕ}

def Reserve (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (I:Ideal Ambient):Prop:=
  ∀ r : ℕ, 0 < r → r ≤ s.J → ∀Q∈evaluated Crt word s (ceiling s r h-1),orderOn I Q r

theorem reserve_caps (hq:band Crt word s (ceiling s q h) x Q):RowCaps Q s:=by
  intro j i nz
  exact evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ hq) j i nz

theorem reserve_order (sv:∀I∈S,Reserve Crt word s I) (pos:0<q) (sm:q≤s.J)
    (hq:band Crt word s (ceiling s q h) x Q):∀I∈S,orderOn I Q q:=by
  intro I hi
  exact sv I hi q pos sm Q (KoalaRect.rectEvaluated_le Crt word _ _ _ hq)

theorem reserve_ordinary (ord:Stage.Ordinary P u.shape qm (u.value qm Crt word))
    (le:q≤qm) (V:Jet→Prop) (incl:∀Q,u.value q Crt word Q→V Q) :
    Stage.Ordinary P u.shape q V:=by
  intro f ir dv us jd sl all
  have inc : rectEvaluated Crt word u.shape (ceiling u.shape qm h-1) (fun _=>u.side) ≤
      rectEvaluated Crt word u.shape (ceiling u.shape q h-1) (fun _=>u.side):=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R mem
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl (Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le 1)) _) 1) mem.1,mem.2⟩
  have ch:=ord f ir dv us jd sl (fun Q hQ=>all Q (incl Q (inc hQ)))
  exact ⟨(Nat.mul_le_mul_left _ le).trans ch.1,(Nat.mul_le_mul_left _ le).trans ch.2⟩

def Basis (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (es:List Point):Prop:=
  ∃ e∈es,∃ E, Given P Crt word u x q0 e E

def Quote (u:Bank) (q0 qm:ℕ) (es:List Point) (k:Fin 4) (q L:ℕ):Prop :=
  ∃r:Four,∃ ps:List Entry,∃ A J:ℕ, r.get k=L ∧ Entries4 u q q0 ps ∧
    (∀e∈es,Guard4 u r A J ps e) ∧ u.Fit q ∧ q0≤q ∧ q≤qm

def Ledger (u:Bank) (q0 qm:ℕ) (es:List Point) (k:Fin 4) (m:ℕ) (s:Shape) (N:ℕ):Prop :=
  ∃T:Scale,Costed m q0 (pairCap s u.shape k) N T ∧
  ∀v∈T.2.2,T.1≤v.2.1*v.1∧Quote u q0 qm es k v.1 v.2.2

structure Holds (S:Finset (Ideal Ambient)) (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (q0:ℕ) (es:List Point) (H:Jet) :Prop where
  use:Basis P Crt word u (fun _=>u.side) q0 es
  st:Stage S P u.shape
  nz:P≠0
  hp:RowCaps H u.shape
  avoid:NoMovingCommon P H
  pass:∀I∈S,orderOn I H q0
  all:∀I∈S,Reserve Crt word u.shape I

theorem Holds.limit (b:Holds S P Crt word u q0 es H) (cap:RowCaps P s)
    (sm:m<K1.p) (on:∀I∈S,orderOn I P m)
    {p1 p2:Probe} (fits:u.Fit qm) (ini:q0≤qm)
    (bas:OrdinaryOK u qm p1 p2) (price:Ledger u q0 qm es k m s N):
    mass S k≤N:=by
  obtain ⟨e,he,E,ge⟩:=b.use
  have pos:=ge.old
  have sm0:=ini.trans fits.2.2.1
  have ord:=ordinary (P:=P) (Crt:=Crt) (word:=word) ge.good ge.lo ge.hi fits bas
  obtain ⟨T,cheap,book⟩:=price
  apply priced b.st.live b.st.narrow b.nz cap m q0 N T sm on _ _ cheap
  · let V:=fun Q:Jet=>u.value q0 Crt word Q∨Q=H
    apply b.st.first b.nz pos sm0 (V:=V) _ (reserve_ordinary ord ini V (fun _ p=>Or.inl p))
    · intro f ir dv us pn
      exact ⟨H,Or.inr rfl,Layer89.avoid b.avoid ir dv us pn⟩
    · rintro Q (mem|rfl)
      · exact ⟨reserve_caps mem,reserve_order b.all pos sm0 mem⟩
      · exact ⟨b.hp,b.pass⟩

  · intro v hv
    obtain ⟨de,r,ps,A,J,eq,valid,guard,fit,lo,hi⟩:=book v hv
    refine ⟨de,?_⟩
    have pq:=pos.trans_le lo
    have sq:=fit.2.2.1
    let V:=u.value v.1 Crt word
    have test:Stage.Pass S u.shape v.1 V:=fun _ mem=>⟨reserve_caps mem,
      reserve_order b.all pq sq mem⟩
    have dm:0<h:=by have:=ge.lo;omega
    refine b.st.step b.nz pq sq test (reserve_ordinary ord hi V (fun _ p=>p))
      (moving_test dm fit.2.1) ?_
    intro G dv fg
    rw [←eq]
    exact ge.four_fee lo fit dv fg valid (guard _ he)

def AxQuote (u:Bank) (sideX q0:ℕ) (es:List Point) (q L:ℕ):Prop :=
  ∃ ps:List Entry,∃ J:ℕ, Entries u sideX q q0 ps ∧ (∀e∈es,Guard u sideX L J ps e) ∧ u.Fit q ∧ q0≤q

def AxLedger (u:Bank) (sideX q0:ℕ) (es:List Point) (m:ℕ) (s:Shape) (N:ℕ):Prop :=
  ∃T:Scale,Costed m q0 (s.U*u.shape.J+sideX*s.J) N T ∧
  ∀v∈T.2.2,T.1≤v.2.1*v.1∧AxQuote u sideX q0 es v.1 v.2.2

abbrev sideBank (u:Bank) (sideX:ℕ) :Shape:={u.shape with U:=sideX}

structure AxHolds (S:Finset (Ideal Ambient)) (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (i:Fin 2) (sideX q0:ℕ) (es:List Point) (H:Jet) :Prop where
  use:Basis P Crt word u (byAxis i sideX u.side) q0 es
  st:Stage S P (sideBank u sideX)
  nz:P≠0
  hp:Ax.Fit H (sideBank u sideX) i
  avoid:NoMovingCommon P H
  pass:∀I∈S,orderOn I H q0
  all:∀I∈S,Reserve Crt word u.shape I

theorem AxHolds.limit {i:Fin 2} (b:AxHolds S P Crt word u i sideX q0 es H)
    (sx:Ax.wid P i≤s.U) (sj:P.natDegree≤s.J) (sm:m<K1.p) (on:∀I∈S,orderOn I P m)
    (ini:q0≤u.shape.J) (price:AxLedger u sideX q0 es m s N):
    (∑ I∈S,axisLength i I)≤N:=by
  obtain ⟨e,he,E,ge⟩:=b.use
  obtain ⟨T,cheap,book⟩:=price
  have pos:=ge.old
  refine Ax.priced (s:=s) b.st.live b.nz sx sj m q0 N T sm on
    (Ax.primary b.st b.nz pos ini b.avoid b.hp b.pass) ?_ cheap
  intro v hv
  obtain ⟨de,ps,J,valid,guard,fit,lo⟩:=book v hv
  refine ⟨de,?_⟩
  have pq:=pos.trans_le lo
  have sq:=fit.2.2.1
  let V:=band Crt word u.shape (ceiling u.shape v.1 h) (byAxis i sideX u.side)
  have test:Ax.Pass S (sideBank u sideX) i v.1 V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (reserve_caps mem) 1),
      reserve_order b.all pq sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by have:=ge.lo;omega
  refine Ax.stage_step b.st b.nz pq sq test (moving_test dm fit.2.1) ?_
  intro G dv fg
  exact ge.axis_fee lo fit dv fg valid (guard _ he)

end Dir

end Layer89
end
end
