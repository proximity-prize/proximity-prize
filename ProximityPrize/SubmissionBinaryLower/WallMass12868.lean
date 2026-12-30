import ProximityPrize.SubmissionBinaryLower.Narrow61Base
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.NarrowPair74
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.FinalTiny73
import ProximityPrize.SubmissionBinaryLower.JointC78
import ProximityPrize.SubmissionBinaryLower.GridD78
import ProximityPrize.SubmissionBinaryLower.Height78
import ProximityPrize.SubmissionBinaryLower.G32Reduce78
import ProximityPrize.SubmissionBinaryLower.FinalJoint73
import ProximityPrize.SubmissionBinaryLower.JointEleven73
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
section Pair75
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7900000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ucG.pair32x77
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
local notation "sw" => Bivariate.swap
private theorem swapCoeff (p : F[X][X]) (i j : ℕ) :
 ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial,Finsupp.single_apply, *]
variable {P Q : F[X][X]} {h e u : F[X]} {s d : ℕ}
private theorem coef (bd : (sw P).natDegree <= s) (i : ℕ) :
    (P.coeff i).natDegree <= s := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [<-swapCoeff, coeff_eq_zero_of_natDegree_lt (bd.trans_lt hj),coeff_zero]
private theorem prodCap (a : (sw P).natDegree <= s) (b : (sw Q).natDegree <= d) :
    (sw (P*Q)).natDegree <= s+d := by
  rw [map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add a b)
private theorem sumCap (a : (sw P).natDegree <= s) (b : (sw Q).natDegree <= s) :
    (sw (P+Q)).natDegree <= s := by
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le a b)
private theorem leading (nz:P≠0) (sep:(sw P).natDegree<h.natDegree) :
    P.eval h≠0 /\ (P.eval h).natDegree=P.leadingCoeff.natDegree+P.natDegree*h.natDegree := by
  have hn:h≠0:=by intro z;rw[z,natDegree_zero] at sep;omega
  have ln:P.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr nz
  have lead:=mul_ne_zero ln (pow_ne_zero P.natDegree hn)
  have top:=natDegree_mul ln (pow_ne_zero P.natDegree hn)
  rw[natDegree_pow] at top
  rw[eval_eq_sum_range' (Nat.lt_succ_self P.natDegree),Finset.sum_range_succ,coeff_natDegree]
  by_cases p0:P.natDegree=0
  .simp only[p0,Finset.range_zero,Finset.sum_empty,zero_add] at top lead ⊢
   exact ⟨lead,top⟩
  have b:(∑ i∈Finset.range P.natDegree,P.coeff i*h^i).natDegree
       <= (sw P).natDegree+(P.natDegree-1)*h.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have t:=Finset.mem_range.mp hi
    exact natDegree_mul_le.trans (Nat.add_le_add (coef le_rfl i)
      (by rw[natDegree_pow];exact Nat.mul_le_mul_right _ (by omega)))
  have eq:=Nat.sub_add_cancel (show 1<=P.natDegree by omega)
  have t:=congrArg (· * h.natDegree) eq
  rw [Nat.add_mul,one_mul] at t
  have z := natDegree_add_eq_right_of_natDegree_lt
    (b.trans_lt (show _ < (P.leadingCoeff*h^P.natDegree).natDegree by omega))
  exact ⟨by intro bad; rw[bad,natDegree_zero] at z;omega,z.trans top⟩
private theorem capDiv (a : P ∣ Q) (b : Q≠0) (k : Q.natDegree<=s) (l : (sw Q).natDegree<=d) :
    P.natDegree<=s /\ (sw P).natDegree<=d := by
  refine ⟨(natDegree_le_of_dvd a b).trans k,?_⟩
  exact (natDegree_le_of_dvd (map_dvd sw a) (fun z=>b (by
    have eq:=congrArg sw z
    simpa only [Bivariate.swap_swap_apply,map_zero] using eq))).trans l
private theorem reduce (A B C₀ : F[X][X]) (r : IsRelPrime P Q)
    (p:P≠0) (q:Q≠0)
    (f:A*P^2+B*P*Q+C₀*Q^2=0)
    (nz:A≠0\/B≠0\/C₀≠0)
    (a:A.natDegree<=2) (b:B.natDegree<=2) (c:C₀.natDegree<=2)
    (a':(sw A).natDegree<=s) (b':(sw B).natDegree<=s) (c':(sw C₀).natDegree<=s) :
    (P.natDegree<=2 /\ (sw P).natDegree<=s) /\ (Q.natDegree<=2 /\ (sw Q).natDegree<=s) := by
  have pc:P∣C₀:=(r.pow_right (n:=2)).dvd_of_dvd_mul_right
    (show P∣C₀*Q^2 from ⟨-(A*P+B*Q),by linear_combination f⟩)
  have qa:Q∣A:=(r.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
    (show Q∣A*P^2 from ⟨-(B*P+C₀*Q),by linear_combination f⟩)
  constructor
  . by_cases cn:C₀=0
    .rw[cn,zero_mul,add_zero] at f
     have y:A*P+B*Q=0:=mul_right_cancel₀ p (by rw[zero_mul];linear_combination f)
     have bn:B≠0:=by
       intro z
       rw[z,zero_mul,add_zero] at y
       have az:=(mul_eq_zero.mp y).resolve_right p
       simp only[cn,z,az,ne_eq,not_true_eq_false,or_self] at nz
     exact capDiv (r.dvd_of_dvd_mul_right (show P∣B*Q from ⟨-A,by linear_combination y⟩)) bn b b'
    exact capDiv pc cn c c'
  by_cases an:A=0
  .rw[an,zero_mul,zero_add] at f
   have y:B*P+C₀*Q=0:=mul_right_cancel₀ q (by rw[zero_mul];linear_combination f)
   have bn:B≠0:=by
     intro z
     rw[z,zero_mul,zero_add] at y
     have cz:=(mul_eq_zero.mp y).resolve_right q
     simp only[an,z,cz,ne_eq,not_true_eq_false,or_self] at nz
   exact capDiv (r.symm.dvd_of_dvd_mul_right (show Q∣B*P from ⟨-C₀,by linear_combination y⟩)) bn b b'
  exact capDiv qa an a a'
private theorem quadForm (bd:P.natDegree<=2) :
    P=C (P.coeff 2)*X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
  have h:=P.as_sum_range_C_mul_X_pow' (show P.natDegree<3 by omega)
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using h
private theorem reducedPair (p:P≠0) (q:Q≠0) (r:IsRelPrime P Q)
    (a b c A B D : F[X]) (an:a≠0)
    (ep:P=C a*X^2+C b*X+C c) (eq:Q=C A*X^2+C B*X+C D)
    (dp:P.natDegree=2) :
    (a*B-A*b)*(b*D-B*c)≠(a*D-A*c)^2 := by
  intro det
  let M:=a*B-A*b
  let N:=a*D-A*c
  let R:=b*D-B*c
  have d:C M*C R=(C N)^2:=by rw[<-map_mul,<-map_pow];exact congrArg C det
  have cross:C M*X+C N=C a*Q-C A*P:=by
    rw[ep,eq]
    simp only [M,N,map_sub,map_mul]
    ring
  have aux:C N*X+C R=(C a*X+C b)*Q-(C A*X+C B)*P:=by
    rw[ep,eq]
    simp only [N,R,map_sub,map_mul]
    ring
  have reduceMinor : ∀ z75 : F[X][X], z75.natDegree <= 1 -> P ∣ z75 * Q -> z75 = 0 := by
    intro z75 lo d75
    apply Classical.byContradiction
    intro zn
    have hi:=natDegree_le_of_dvd (r.dvd_of_dvd_mul_right d75) zn
    omega
  have mn:M≠0:=by
    intro t
    rw[t,map_zero,zero_mul] at d
    have nz:=eq_zero_of_pow_eq_zero d.symm
    rw[t,map_zero,zero_mul,nz,zero_add] at cross
    have ca:=reduceMinor (C a) (by rw[natDegree_C];omega)
      ⟨C A,by linear_combination -cross⟩
    exact C_ne_zero.mpr an ca
  let U:F[X][X]:=C M*(C a*X+C b)-C N*C a
  let V:F[X][X]:=C M*(C A*X+C B)-C N*C A
  have z:U=0:=by
    refine reduceMinor U ?_ ⟨V,?_⟩
    .unfold U
     exact (natDegree_sub_le _ _).trans (max_le
       (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact
         (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X])) (by rw[natDegree_C];omega))))
       (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_C];omega)))
    .unfold U V
     linear_combination d-C M*aux+C N*cross
  have val:=congrArg (fun v:F[X][X] => v.coeff 1) z
  simp only [U,mul_add,<-mul_assoc,<-map_mul,coeff_sub,coeff_add,coeff_mul_X,coeff_zero,
    coeff_C,one_ne_zero,ite_false,ite_true,add_zero,sub_zero] at val
  exact mul_ne_zero mn an val
private theorem gapPair (p:P≠0) (q:Q≠0) (r:IsRelPrime P Q)
    (dp:P.natDegree<=2) (dq:Q.natDegree<=2)
    (ds:(sw P).natDegree<=s) (dt:(sw Q).natDegree<=s)
    (sep:s<h.natDegree)
    (cp:IsCoprime u e) (un:u≠0) (en:e≠0)
    (top:e.natDegree<=u.natDegree)
    (lower:h.natDegree+s<u.natDegree) (upper:u.natDegree+3*s<2*h.natDegree)
    (rel:P.eval h*e=Q.eval h*u) : False := by
  obtain ⟨pn,hp⟩:=leading p (ds.trans_lt sep)
  obtain ⟨qn,hq⟩:=leading q (dt.trans_lt sep)
  have dv:u∣P.eval h:=cp.dvd_of_dvd_mul_right ⟨Q.eval h,by rw[rel,mul_comm]⟩
  obtain ⟨w,hw⟩:=dv
  have wn:w≠0:=by intro z;rw[z,mul_zero] at hw;contradiction
  have hw':Q.eval h=e*w:=by
    apply mul_right_cancel₀ un
    rw[<-rel,hw];ring
  rw[hw,natDegree_mul un wn] at hp
  rw[hw',natDegree_mul en wn] at hq
  have hp':P.leadingCoeff.natDegree<=s:=by rw[leadingCoeff];exact coef ds _
  have dp2:P.natDegree=2:=by
    by_contra hx
    have t:=Nat.mul_le_mul_right h.natDegree (show P.natDegree<=1 by omega)
    omega
  rw[dp2] at hp
  let a:=P.coeff 2
  let b:=P.coeff 1
  let c:=P.coeff 0
  let A:=Q.coeff 2
  let B:=Q.coeff 1
  let D:=Q.coeff 0
  have ale:a=P.leadingCoeff:=by rw[leadingCoeff,dp2]
  have an:a≠0:=ale.symm ▸ leadingCoeff_ne_zero.mpr p
  have lead:A.natDegree<=a.natDegree:=by
    rw[ale]
    by_cases d:Q.natDegree=2
    .have eA:A=Q.leadingCoeff:=by rw[leadingCoeff,d]
     rw[eA];rw[d] at hq;omega
    have z:A=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    rw[z,natDegree_zero];omega
  have db:b.natDegree<=s:=coef ds _
  have dc:c.natDegree<=s:=coef ds _
  have dB:B.natDegree<=s:=coef dt _
  have dD:D.natDegree<=s:=coef dt _
  have ep:P=C a*X^2+C b*X+C c:=quadForm dp
  have eq:Q=C A*X^2+C B*X+C D:=quadForm dq
  rw[ep,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at hw
  rw[eq,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at hw'
  let M:=a*B-A*b
  let N:=a*D-A*c
  let R:=b*D-B*c
  have ne:M*R≠N^2:=reducedPair p q r _ _ _ _ _ _ an ep eq dp2
  have x:M*h+N=w*(a*e-A*u):=by
    unfold M N;linear_combination a*hw'-A*hw
  have y:N*h+R=w*((a*h+b)*e-(A*h+B)*u):=by
    unfold N R;linear_combination (a*h+b)*hw'-(A*h+B)*hw
  have div:w∣M*R-N^2:=⟨M*((a*h+b)*e-(A*h+B)*u)-N*(a*e-A*u),by linear_combination M*y-N*x⟩
  have size:=natDegree_le_of_dvd div (sub_ne_zero.mpr ne)
  have dm:M.natDegree<=a.natDegree+s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dn:N.natDegree<=a.natDegree+s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dr:R.natDegree<=2*s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  rw[<-ale] at hp hp'
  have cap:(M*R-N^2).natDegree<=a.natDegree+3*s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
theorem incompatible {A B D : F[X][X]} (cp:IsCoprime u e) (un:u≠0) (en:e≠0)
    (top:e.natDegree<=u.natDegree)
    (lower:h.natDegree+s<u.natDegree) (upper:u.natDegree+3*s<2*h.natDegree)
    (width:s+2*d<h.natDegree)
    (capP:(sw P).natDegree<=d) (capQ:(sw Q).natDegree<=d)
    (sh:P≠0\/Q≠0) (rl:P.eval h*e=Q.eval h*u)
    (a:A.natDegree<=2) (b:B.natDegree<=2) (c:D.natDegree<=2)
    (a':(sw A).natDegree<=s) (b':(sw B).natDegree<=s) (c':(sw D).natDegree<=s)
    (nz:A≠0\/B≠0\/D≠0)
    (f:A.eval h*u^2+B.eval h*u*e+D.eval h*e^2=0) : False := by
  have pn:P≠0:=by
    intro z
    have qn:=sh.resolve_left (not_not.mpr z)
    have q0:=(leading (h:=h) qn (capQ.trans_lt (by omega))).1
    rw[z,eval_zero,zero_mul] at rl
    exact mul_ne_zero q0 un rl.symm
  have hp:=(leading (h:=h) pn (capP.trans_lt (by omega))).1
  have qn:Q≠0:=by
    intro z
    rw[z,eval_zero,zero_mul] at rl
    exact mul_ne_zero hp en rl
  obtain ⟨p,q,ep,eq,cop⟩:=extract_gcd P Q
  have rel:IsRelPrime p q:=gcd_isUnit_iff_isRelPrime.mp cop
  have np:p≠0:=by intro z;rw[z,mul_zero] at ep;contradiction
  have nq:q≠0:=by intro z;rw[z,mul_zero] at eq;contradiction
  have cp':(sw p).natDegree<=d:=(capDiv (show p∣P from ⟨gcd P Q,by exact ep.trans (mul_comm _ _)⟩) pn le_rfl capP).2
  have cq':(sw q).natDegree<=d:=(capDiv (show q∣Q from ⟨gcd P Q,by exact eq.trans (mul_comm _ _)⟩) qn le_rfl capQ).2
  have g:(gcd P Q).eval h≠0:=by
    intro z
    apply hp
    exact (congrArg (fun v:F[X][X] => v.eval h) ep).trans (by simp only[eval_mul,z,zero_mul])
  have lin:p.eval h*e=q.eval h*u:=by
    apply mul_left_cancel₀ g
    have k₁:P.eval h=(gcd P Q).eval h*p.eval h:=
      (congrArg (fun v:F[X][X] => v.eval h) ep).trans (by rw[eval_mul])
    have k₂:Q.eval h=(gcd P Q).eval h*q.eval h:=
      (congrArg (fun v:F[X][X] => v.eval h) eq).trans (by rw[eval_mul])
    rw[k₁,k₂] at rl
    simp only[mul_assoc] at rl
    exact rl
  have tr:A*p^2+B*p*q+D*q^2=0:=by
    by_contra ht
    have sz:(sw (A*p^2+B*p*q+D*q^2)).natDegree<h.natDegree:=by
      simp only[pow_two,mul_assoc]
      refine lt_of_le_of_lt ?_ (show s+(d+d)<h.natDegree by omega)
      exact sumCap (sumCap (prodCap a' (prodCap cp' cp')) (prodCap b' (prodCap cp' cq')))
        (prodCap c' (prodCap cq' cq'))
    apply (leading (h:=h) ht sz).1
    simp only[eval_add,eval_mul,eval_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 en)
    rw[zero_mul]
    linear_combination q.eval h^2 * f +
      (A.eval h*(p.eval h*e+q.eval h*u)+B.eval h*q.eval h*e)*lin
  obtain ⟨⟨d₁,x₁⟩,⟨d₂,x₂⟩⟩:=reduce A B D rel np nq tr nz a b c a' b' c'
  exact gapPair np nq rel d₁ d₂ x₁ x₂ (by omega) cp un en top lower upper lin
variable {S:Source F} {l p:F[X]} {m n k : ℕ}
private def panel (w:Fin (m+1) -> Fin (k+1) -> F) : F[X][X] :=
  ∑ i,C (row (w i))*X^i.val
private theorem panelDeg (w:Fin (m+1) -> Fin (k+1) -> F) :
    (panel w).natDegree<=m /\ (sw (panel w)).natDegree<=k := by
  constructor
  . apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
  simp only [panel,map_sum,map_mul,map_pow,Bivariate.swap_C,Bivariate.swap_Y]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by
    rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
    exact natDegree_map_le.trans (row_deg _))
private theorem panelZero (w:Fin (m+1) -> Fin (k+1) -> F)
    (z:panel w=0) (i:Fin (m+1)) (t:Fin (k+1)):w i t=0:=by
  apply row_zero (w i) _ t
  have eq:=congrArg (fun v:F[X][X] => v.coeff i.val) z
  simpa only[panel,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,coeff_zero] using eq
private theorem panelCut {P D c r : ℕ} (f:Frame S P D h l p)
    (dh:h.natDegree=D) (dhp:0<D) (dc:max S.e.natDegree p.natDegree<=c)
    (rp:0<r) (le:r<=P) (count:(m*c+k+1)*r<(m+1)*(n+1)*(k+1))
    (bad:¬ Cut S ((m*D+n*S.U.natDegree+k)/r)) :
    ∃ A:Fin (n+1) -> F[X][X],
      (∀ j,(A j).natDegree<=m /\ (sw (A j)).natDegree<=k) /\
      (∃ j,A j≠0) /\
      (∑ j,(A j).eval h * S.U^j.val * (S.e^S.ℓ)^(n-j.val))=0 := by
  have ax:=f.u4e dh dhp c dc
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin (n+1) × Fin (m+1) × Fin (k+1)) : F[X] :=
    h^z.2.1.val * S.U^z.1.val * (S.e^S.ℓ)^(n-z.1.val) * X^z.2.2.val
  have pk (z):Packed S m (n*S.ℓ) (m*c+k) (B z):=by
    have a:Packed S m 0 (m*c) (h^z.2.1.val):=by
      have q:=(ax.1.pow (m-z.2.1.val)).mul (ax.2.pow z.2.1.val)
      have t:z.2.1.val<=m:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <-add_mul,Nat.sub_add_cancel t] at q
      exact q
    have b:Packed S 0 (n*S.ℓ) 0 (S.U^z.1.val * (S.e^S.ℓ)^(n-z.1.val)):=by
      have q:=(pu.pow z.1.val).mul (pv.pow (n-z.1.val))
      rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.1.val+(n-z.1.val)=n by omega] at q
      exact q
    simpa only [B,add_zero,zero_add,<-mul_assoc] using ((a.mul b).shift z.2.2.val).raise
      (c':=m*c+k) (by omega)
  have deg (z):(B z).natDegree<=m*D+n*S.U.natDegree+k:=by
    have d₁:(h^z.2.1.val).natDegree<=m*D:=by
      rw[natDegree_pow,dh];exact Nat.mul_le_mul_right _ (by omega)
    have d₂:(S.U^z.1.val*(S.e^S.ℓ)^(n-z.1.val)).natDegree<=n*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow,f.len]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show P*S.e.natDegree<=S.U.natDegree by
        have ht:=f.top;omega)) _).trans
      rw[<-add_mul,show z.1.val+(n-z.1.val)=n by omega]
    unfold B
    rw[mul_assoc (h^z.2.1.val) (S.U^z.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add d₁ d₂))
      (by rw[natDegree_X_pow];omega))
  have lose:¬∀ (w:Fin (n+1) × Fin (m+1) × Fin (k+1) -> F),w≠0 ->
      (∑ z,C (w z)*B z)≠0:=by
    intro good
    have ct:(m*c+k+1)*r<Fintype.card (Fin (n+1) × Fin (m+1) × Fin (k+1)):=by
      simp only[Fintype.card_prod,Fintype.card_fin]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using count
    obtain ⟨Q,qn,qd,cut⟩:=interpolateWith S B m (n*S.ℓ) (m*c+k) r _ pk deg good
      (by rwa[f.len]) ct
    apply bad
    refine ⟨r,rp,Q,qn,?_,cut⟩
    rw[Nat.mul_comm _ r]
    exact lt_of_le_of_lt qd (Nat.lt_mul_div_succ _ rp)
  push Not at lose
  obtain ⟨w,nz,van⟩:=lose
  let A (j:Fin (n+1)):=panel (m:=m) (k:=k) (fun i t=>w (j,i,t))
  refine ⟨A,fun _=>panelDeg _,?_,?_⟩
  .by_contra! zero
   apply nz
   funext ⟨j,i,t⟩
   exact panelZero _ (zero j) i t
  rw[<-van,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only[A,panel,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Fintype.sum_prod_type,
    Finset.sum_mul,row]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  unfold B
  ring
theorem pairCuts {P D c m r t:ℕ} (f:Frame S P D h l p)
    (dh:h.natDegree=D) (dhp:0<D) (dc:max S.e.natDegree p.natDegree<=c)
    (rp:0<r) (le:r<=P) (count:(m*c+d+1)*r<(m+1)*2*(d+1))
    (tp:0<t) (le':t<=P) (count':(2*c+s+1)*t<3*3*(s+1))
    (lower:D+s<S.U.natDegree) (upper:S.U.natDegree+3*s<2*D) (width:s+2*d<D) :
    Cut S ((2*D+2*S.U.natDegree+s)/t) \/ Cut S ((m*D+S.U.natDegree+d)/r):=by
  by_contra! contra
  obtain ⟨a,da,⟨i,ai⟩,ha⟩:=panelCut (m:=2) (n:=2) (k:=s) f dh dhp dc tp le' count' contra.1
  obtain ⟨b,db,⟨j,bj⟩,hb⟩:=panelCut (m:=m) (n:=1) (k:=d) f dh dhp dc rp le count
    (by simpa only [one_mul] using contra.2)
  have top:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by
    rw[natDegree_pow,f.len];have ht:=f.top;omega
  have lin:(-b 0).eval h*S.e^S.ℓ=(b 1).eval h*S.U:=by
    rw[Fin.sum_univ_two] at hb
    simp only[Fin.val_zero,Fin.val_one,Nat.sub_zero,Nat.sub_self,pow_one,pow_zero,mul_one] at hb
    rw[eval_neg]
    linear_combination -hb
  refine incompatible (s:=s) (d:=d) (A:=a 2) (B:=a 1) (D:=a 0) f.redU f.un (pow_ne_zero _ f.en)
    top (by omega) (by omega) (by omega) (by rw[map_neg,natDegree_neg];exact (db 0).2)
    (db 1).2 ?_ lin (da 2).1 (da 1).1 (da 0).1 (da 2).2 (da 1).2 (da 0).2 ?_ ?_
  .fin_cases j
   .left;exact neg_ne_zero.mpr bj
   .right;exact bj
  .fin_cases i
   .exact Or.inr (Or.inr ai)
   .exact Or.inr (Or.inl ai)
   .exact Or.inl ai
  rw[Fin.sum_univ_three] at ha
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,Nat.sub_self,
    show (2:ℕ)-1=1 by decide,pow_one,pow_zero,mul_one] at ha
  linear_combination ha
end
end ProximityPrize.SubmissionBinaryLower.ucG.pair32x77
end Pair75
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem uA2h (G U:K[X]) (sites:Finset L):Mass G U sites<=(U.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((U.map jK).rootMultiplicity x):ℤ))
 .apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
private theorem fine64 (J U:K[X]) (j:ℕ) (jn:J≠0) (ys:U.Separable)
  (sites:Finset L):Mass (J^(2^j)) U sites<=(J.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((J.map jK).rootMultiplicity x):ℤ))
 .apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split
  .next pos =>
    have pos':0<((J ^ (2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J ^ (2^j)).map jK).eval x)=0 :=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact (pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 contour32x77:H=32->y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ 1152*m<=7340032+173*y \/ (23296<=y /\ 7*m<=49151+y) \/ (y=4*z+16384 /\ m+15360<=y) \/ (y=4*z+24576 /\ 9*m<=73727+y) \/ (y=4*z+8192 /\ y<=23167 /\ 1408*m<=10260480+183*y) \/ (y=4*z+8192 /\ 23168<=y /\ 1152*m<=8241152+164*y)
 rect32x77:H=32->y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ 4*z+8192<=y
 mid128x77:H=128->y<=6144 \/ 8192<=y \/ 2*m+2480<=y
 half1024x77:H=1024->y<=3072 \/ 4096<y \/ m<=267
 twin32:H=32->y<=18688 \/ 23936<=y \/ 64*m<=262144+17*y \/ 1152*m<=8388608+164*y
 joint64_76:H=64->4*z+16384<=y\/1408*m<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint32_76:H=32->4*z+4096<=y\/704*m<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*m<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 joint256_76:H=256->(z=0\/1536<y\/m<=148)/\(z=0\/2560<y\/1023*m<=30783+93*y)/\(z=0\/3584<y\/1023*m<=30783+108*y)/\(z=0\/4608<y\/1023*m<=30783+123*y)
 direct:m<=y
 fine2048:2048<=H->2048*m<=524288+z
 fine512:512<=H->512*m<=524288+z
 fine256:256<=H->256*m<=524288+z
 fine:128<=H->128*m<=524288+z
 band66:H=32->y<=5504 \/ 7424<y \/ (5568<=y/\640*m<=2097152+261*y)
 refined32x77:H=32->y<=7040 \/ (32768<=y /\ (256*m<=36793+129*y /\ (y<=12288 \/ 256*m<=33826+129*y))) \/ ((256*m<=36793+129*y /\ (y<=12288 \/ 256*m<=33826+129*y)) /\ (20*m<=11*y /\ (y<=15744 \/ 128*m<=24576+65*y)))
 low6471:H=64->2304<y \/ 2*m<=y+8 \/ (768<=y /\ 256*m<=8768+129*y)
 refined64x76:H=64->y<=2304 \/ (32768<=y /\ 512*m<=18237+257*y) \/ (512*m<=18237+257*y /\ (20*m<=11*y /\ (y<=9344 \/ 25*m<=13*y) /\ 2432<=y /\ 256*m<=9258+132*y))
 rev32:H=32->18624<=y->19200<=y \/ 3*m<=16834+y
 p32:H=32->(64<=y/\y<=12736/\1152*m<=8388608+164*y)\/(12800<=y/\y<=14016/\896*m<=6291456+149*y)\/
  (14080<=y/\y<=15104/\640*m<=4194304+138*y)\/(15168<=y/\y<=15744/\384*m<=2097152+131*y)\/
  (15808<=y/\y<=18560/\3*m<=16819+y)\/18624<=y
 p64:H=64->(128<=y/\y<=3072)\/(3200<=y/\y<=9344/\256*m<=8319+164*y)\/
  (9472<=y/\y<=10880/\3*m<=8319+y)\/11008<=y
 p128:H=128->(256<=y/\y<=768/\m<=278/\(y=256→m<=1))\/(1024<=y/\y<=3840/\2*m+160<=y)\/
  (4096<=y/\y<=6144/\2*m+z<=y+120)\/6400<=y
 p256:H=256->(y=512/\m<=1)\/(y=1024/\m<=64)\/(y=1536/\m<=172)\/
  (2048<=y/\y<=2560/\m<=266)\/(3072<=y/\y<=3584/\m<=698)\/(4096<=y/\y<=4608/\m<=698)\/5120<=y
 p512:H=512->(y=1024/\m<=1)\/(y=2048/\m<=128)\/(y=3072/\m<=205)\/
  (y=4096/\2*m+z<=2048)\/5120<=y
 p1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<=y
 pow:1024<H->2048<=H
 pair1671:H=16->(32767<=y \/ 320*m<=2097152+133*y /\ (y<=17248 \/ 576*m<=2097152+265*y)) /\ (13520<=y \/ 448*m<=2097152+199*y)
 joint16:H=16->31000<=y \/ 320*m<=2097152+133*y /\ (y<=12032 \/ 576*m<=2097152+265*y)
 uAA3:H=32->y<=1408 \/ 7104<=y \/ (y=2048 /\ z=0) \/ 128*m<=17408+68*y
 medium68:H=32->y<=2432 \/ 7040<y \/ (2496<=y /\ y<=7040 /\ 4*m<=3*y)
 envelope64:H=64->y<=3072 \/ (y<=9344 /\ 256*m<=9258+132*y) \/ (9472<=y /\ 255*m<=12867+128*y) \/ 14336<=y
 uBOe:H=128->y<=512 \/ (y=768/\z=128/\m<=161) \/ (y=1024/\z<=128/\m<=210) \/ (y=1280/\z=256/\m<=249) \/ (y=1536/\z<=256/\m<=316) \/ (y=1792/\z=384/\m<=350) \/ (y=2048/\z<=384/\m<=550/\4*m+z<=2200) \/ (2304<=y/\2*m+1370<=y/\(y<=3840\/2*m+1460<=y)) \/ 7936<=y
 middle128:H=128->y<=6144 \/ 8192<=y \/ (6400<=y /\ 2*m+2000<=y)
 envelope128:H=128->(y=512→m<=64) /\ (y<=768 \/ 4096<=y \/ 512*m<=28735+148*y \/ (z=0 /\ ((y=1536/\m<=532) \/ (y=2048/\m<=834) \/ (y=2560/\m<=560) \/ (y=3072/\m<=1048) \/ (y=3584/\m<=596)))) /\ (y<=3840 \/ 5*m<=2*y+400 \/ 8704<=y)
 pole256x73:H=256->y<=5120->z=0 \/ 1024*m<=30783+139*y
 eleven73:2048<=H->4096<=H \/ (y=4096 /\ m<=1) \/ 8192<=y
 tight32x74:H=32->y<=20928 \/ 32768<=y \/ (7552*m<=2097152+3771*y /\ (25088<=y \/ 640*m<=4194304+138*y))
 upper16x74:H=16->65536<=y \/ 320*m<=2097152+133*y /\ (y<=17248 \/ 576*m<=2097152+265*y)
 quad76:H=64->((y<=9856 \/ 17280<=y \/ (5*m<=17054+y /\ 1280*m<=4194304+266*y)) /\
  (y<=12416 \/ 14976<=y \/ 8*m<=17312+2*y \/ ((y=4*z+2048 \/ y=4*z+4096) /\ 7*m<=25794+y) \/ y=4*z+8192)) /\
  (3840*m<=6291456+813*y \/ (y=4*z+4096 /\ (y=4096 \/ 8192<=y /\ (3072*m<=4194304+786*y \/ 29184<=y))) \/ (4*z+8192<=y /\ (2816*m<=4194304+790*y \/ 17408<=y))) /\
  (5888*m<=4194304+1838*y \/ y<=2048 \/ (y=4*z+2048 /\ (6400<=y \/ (y=6144 /\ m<=2790))) \/ (y=4*z+4096 /\ (y<=5376 \/ 5632<=y)) \/ (4352+4*z<=y /\ (3840*m<=6291456+813*y \/ 16384+4*z<=y \/
   (y=4*z+8192 /\ (y<=9216 \/ 15872<=y \/ 2816*m+105984<=4194304+790*y)))))
 joint64x78:H=64->y<=9216 \/ 17664<=y \/ y<=4*z+4096 \/ 16384+4*z<=y \/ 3840*m<=6291456+813*y \/ 5888*m<=4194304+1838*y \/ 2304*m<=4194304+524*y \/ (11008<=y /\ 3072*m<=9895936+328*y) \/ (y<=10752 /\ 3072*m<=2097152+1048*y)
 joint32x78:H=32->y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ (y=4*z+16384 /\ 1152*m<=7340032+173*y) \/ (23296<=y /\ 7*m<=49151+y) \/ (y=4*z+16384 /\ m+15360<=y) \/ (y=4*z+24576 /\ 9*m<=73727+y) \/ (y=4*z+8192 /\ y<=21504 /\ 24*m<=51000+9*y) \/ (y=4*z+8192 /\ 21505<=y /\ y<=23167 /\ 1408*m<=10260480+183*y) \/ (y=4*z+8192 /\ 23168<=y /\ 1152*m<=8241152+164*y)
 triple64x73:H=64->3*m<=4550+y
 wedge73:H=128->y<=6144 \/ 512*m<=28735+176*y \/ 8448<=y
 shape73:H=128->y<=4608 \/ 12032<=y \/ 1000*m<=899376+246*y-276*z \/ (10240<=y /\ 4*z+4096<=y)
 joint64:H=64->(y<=3072\/9344<y\/65280*m<=2097152+32868*y)/\(y<=8192\/9856<y\/4*m<=8496+y)/\(y<=8192\/12288<=y\/4*m<=8656+y)/\(y<=12287\/14976<y\/4*m<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\y=4*z+8192))
 joint32:H=32->(y<=8832\/15744<y\/128*m<=18946+67*y)/\(y<9536\/32768<=y\/7552*m<=2097152+3771*y)/\(y<20608\/25408<y\/640*m<=4194304+138*y)
 joint64v2:H=64->(y<=8192\/12288<=y\/128*m<=262144+33*y)/\(y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)))
 joint32v2:H=32->y<20608\/26239<y\/640*m<=4194304+138*y
 joint512v3:H=512->(y<=3072\/4096<y\/m<=267)/\(y<=3072\/4096<y\/0<z\/m<=256)
 joint128v3:H=128->(z=0\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/5120<y\/512*m<=28735+134*y)/\(y<=4096\/5632<y\/512*m<=28735+141*y)/\(y<=4096\/6144<y\/m<=2080)/\(z=0\/6400<y\/512*m<=28735+148*y)
 joint64v3:H=64->y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint32v4:H=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*m<=10373120+183*y)\/(21120<=y/\100*m<=245000+37*y)\/(y=4*z+16384/\m<=y-15360)\/(y=4*z+1024/\896*m<=6291456+149*y)
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem Joint53.uAho {H z y m:ℤ} (w:Joint53 H z y m) (h:H=32):
 y<=7040 \/ 32768<=y \/ (20*m<=11*y /\ (y<=15744 \/ 128*m<=24576+65*y)):=by
 rcases w.refined32x77 h with low|high|⟨_,pair⟩
 .exact .inl low
 .exact .inr (.inl high.1)
 exact .inr (.inr pair)
private theorem uoB (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem joint64_75_v2 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y<=8192 \/ 12288<=y \/ 128*m<=262144+33*y) /\
  (y<=8192 \/ 4*z+16384<=y \/ 128*m<=262144+33*y \/
    (y<=14080 /\ (y=4*z+4096 \/ y=4*z+8192) /\ 7*m<=25731+y) \/
    (14080<y /\ y<=14976 /\ (y=4*z+2048 \/ y=4*z+4096) /\ 7*m<=25794+y) \/
    (14080<y /\ (y=4*z+2048 \/ y=4*z+4096 \/ y=4*z+8192))):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,w,a1,a2⟩:=Frame.uBPV75_hi f
 have val:=bound _ w
 constructor
 .clear a2;unfold y m;lia
 .clear a1;unfold y z m;lia
theorem joint32_75_v2 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y<20608 \/ 26239<y \/ 640*m<=4194304+138*y:=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 by_cases lo:S.U.natDegree<20608
 .left;unfold y;omega
 by_cases hi:26239<S.U.natDegree
 .right;left;unfold y;omega
 right;right
 by_cases mid:S.U.natDegree<=25408
 .have u:=f.witness (uAoE.uC8x75 emb f (by omega) mid)
  have pay:=bound _ u
  unfold y m;omega
 have u:=f.witness (uAoE.uC8x75_hi emb f (by omega) (by omega))
 have pay:=bound _ u
 unfold y m;omega
theorem joint512_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^9)) (ed:B.den=e^(2^9))
  (num:2^9*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y<=3072 \/ 4096<y \/ m<=267) /\ (y<=3072 \/ 4096<y \/ 0<z \/ m<=256):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
  (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=512*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 constructor
 .by_cases out:S.U.natDegree<=3072 \/ 4096<S.U.natDegree
  .omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.U.natDegree<=3072 \/ 4096<S.U.natDegree \/ 0<S.e.natDegree
  .omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega
theorem joint128_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^7)) (ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (z=0 \/ 4608<y \/ 512*m<=28735+127*y) /\
  (y<=4096 \/ 4608<y \/ 512*m<=28735+127*y) /\
  (y<=4096 \/ 5120<y \/ 512*m<=28735+134*y) /\
  (y<=4096 \/ 5632<y \/ 512*m<=28735+141*y) /\
  (y<=4096 \/ 6144<y \/ m<=2080) /\
  (z=0 \/ 6400<y \/ 512*m<=28735+148*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 .by_cases out:S.e.natDegree=0 \/ 4608<S.U.natDegree
  .omega
  have v:=bound _ (f.witness (uk4.uARl_4608 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.U.natDegree<=4096 \/ 4608<S.U.natDegree
  .omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (uk4.uARl_4608 emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.U.natDegree<=4096 \/ 5120<S.U.natDegree
  .omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (uk4.uARl_5120 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  .have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.U.natDegree<=4096 \/ 5632<S.U.natDegree
  .omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (uk4.uARl_5632 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  .have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  .have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.U.natDegree<=4096 \/ 6144<S.U.natDegree
  .omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  .have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  .have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  by_cases d11:a.natDegree=11
  .have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) d11))
   omega
  have v:=bound _ (f.witness (unL.uC87_6144 emb f (by omega) (by omega)))
  omega
 .by_cases out:S.e.natDegree=0 \/ 6400<S.U.natDegree
  .omega
  have v:=bound _ (f.witness (uk4.uARl emb f (by omega) (by omega)))
  omega
theorem joint64_75_v3 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y<=8192 \/ 4*z+16384<=y \/ 128*m<=262144+33*y \/
  ((y=4*z+4096 \/ y=4*z+8192) /\ 1792*m<=6291456+277*y) \/
  (16128<y /\ y=4*z+8192):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.uBPV75_v3
 have pay:=bound M wm
 omega
theorem joint32_75_v4 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y <= 16384 \/ 32768 <= y \/ 4 * z + 32768 <= y \/
      (y <= 21119 /\ 1408 * m <= 10373120 + 183 * y) \/
      (21120 <= y /\ 100 * m <= 245000 + 37 * y) \/
      (y = 4 * z + 16384 /\ m <= y - 15360) \/
      (y = 4 * z + 1024 /\ 896 * m <= 6291456 + 149 * y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, sep, dz, bound⟩ := urb A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, w, hM⟩ := f.uBPV75_32
  have pay := bound M w
  rcases hM with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  . left; unfold y; omega
  . right; left; unfold y; omega
  . right; right; left; unfold y z; omega
  . right; right; right; left; unfold y m; exact ⟨by omega, by omega⟩
  . right; right; right; right; left; unfold y m; exact ⟨by omega, by omega⟩
  . right; right; right; right; right; left; unfold y z m; exact ⟨by omega, by omega⟩
  . right; right; right; right; right; right; unfold y z m; exact ⟨by omega, by omega⟩
theorem joint64_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y<=3072 \/ 9344<y \/ 65280*m<=2097152+32868*y) /\
  (y<=8192 \/ 9856<y \/ 4*m<=8496+y) /\
  (y<=8192 \/ 12288<=y \/ 4*m<=8656+y) /\
  (y<=12287 \/ 14976<y \/ 4*m<=8656+y \/
    ((y=4*z+4096 \/ y=4*z+8192) /\ 7*m<=25731+y) \/
    (14080<y /\ (y=4*z+2048 \/ y=4*z+4096) /\ 7*m<=25794+y) \/
    (14080<y /\ y=4*z+8192)):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 constructor
 .by_cases lo:S.U.natDegree<=3072
  .left;unfold y;lia
  by_cases hi:9344<S.U.natDegree
  .right;left;unfold y;lia
  right;right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
  let B0:=(9258+132*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
   (by omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(8192+100*c+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (100*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by unfold c;omega)
  have v:=bound _ u2
  unfold B1 c at v
  unfold y m;lia
 obtain ⟨M,w,a1,a2,a3⟩:=Frame.uBPV75 f
 have val:=bound _ w
 refine ⟨?_,?_,?_⟩
 .clear a2 a3;unfold y m;lia
 .clear a1 a3;unfold y m;lia
 .clear a1 a2;unfold y z m;lia
theorem joint32_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y<=8832 \/ 15744<y \/ 128*m<=18946+67*y) /\
  (y<9536 \/ 32768<=y \/ 7552*m<=2097152+3771*y) /\
  (y<20608 \/ 25408<y \/ 640*m<=4194304+138*y):=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
 refine ⟨?_,?_,?_⟩
 .by_cases lo:S.U.natDegree<=8832
  .left;unfold y;omega
  by_cases hi:15744<S.U.natDegree
  .right;left;unfold y;omega
  right;right
  let M:=(16384+369+S.U.natDegree)/3
  have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(16687+84*S.U.natDegree)/121
  have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(18946+67*S.U.natDegree)/128
  have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v;unfold y m;omega
 .by_cases lo:S.U.natDegree<9536
  .left;unfold y;omega
  by_cases hi:32768<=S.U.natDegree
  .right;left;unfold y;omega
  right;right
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  let B1:=(16384+59*c+29*S.U.natDegree)/59
  have finish {M0:ℕ} (w0:Witness S M0) (rm:M0+59*c<S.U.natDegree):7552*m<=2097152+3771*y:=by
   have u2:=f.ujm sep hd w0 c (59*c) 29 59 B1 dc rm (by unfold B1 c;omega) (by decide) (by decide)
    (by unfold B1 c;omega) (by omega)
   have v:=bound _ u2
   unfold B1 c at v;unfold y m;omega
  by_cases ub15744:S.U.natDegree<=15744
  .let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd (f.witness cut) 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B0b:=(18946+67*S.U.natDegree)/128
   have u1b:=f.ujm sep hd u1 123 2562 67 128 B0b (by omega)
    (by unfold B0;omega) (by unfold B0b;omega) (by decide) (by decide)
    (by unfold B0b;omega) (by decide)
   exact finish u1b (by unfold B0b c;omega)
  by_cases ub18560:S.U.natDegree<=18560
  .have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  by_cases small73:S.U.natDegree<20992
  .let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  exact finish u1 (by unfold B0 c;omega)
 .by_cases lo:S.U.natDegree<20608
  .left;unfold y;omega
  by_cases hi:25408<S.U.natDegree
  .right;left;unfold y;omega
  right;right
  have u:=f.witness (uAoE.uC8x75 emb f (by omega) (by omega))
  have pay:=bound _ u
  unfold y m;omega
private def cert84_76 : uk4.Certificate 6 4 high8 :=
  ⟨[elt 8542211722908621158, elt 10187867019154914841, elt 11861957741012952159, elt 14513158262217778723],
   [elt 13311555161612622764, elt 11907540216788691547, elt 4127530190234881313, elt 1947129985300564261],
   by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem joint64_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 6)) (ed : B.den = e ^ (2 ^ 6))
    (num : 2 ^ 6 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    4 * z + 16384 <= y \/
    1408 * m <= 2097152 + 395 * y \/
    ((y = 4 * z + 4096 \/ y = 4 * z + 8192) /\ 12288 <= y /\ 1792 * m <= 6291456 + 277 * y) \/
    (16128 < y /\ y = 4 * z + 8192) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 6 J e jn en gd ed num sites low6 high6 8192
    (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 64 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := f.uBPV76_64
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  . left; omega
  . right; left; omega
  . right; right; left; exact ⟨by rcases h1 with h1 | h1 <;> [left; right] <;> omega, by omega, by omega⟩
  . right; right; right; exact ⟨by omega, by omega⟩
theorem joint32_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    4 * z + 4096 <= y \/
    704 * m <= 2097152 + 203 * y \/
    (y = 4 * z + 1024 /\ (32768 < y \/ 896 * m <= 6291456 + 149 * y)) \/
    y = 4 * z + 2048 \/
    (z = 0 /\ (y = 512 \/ y = 1024)) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := f.uBPV76_32
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩
  . left; omega
  . right; left; omega
  . right; right; left; exact ⟨by omega, by rcases h2 with h2 | h2 <;> [left; right] <;> omega⟩
  . right; right; right; left; omega
  . right; right; right; right; exact ⟨by omega, by rcases h2 with h2 | h2 <;> [left; right] <;> omega⟩
theorem joint256_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 8)) (ed : B.den = e ^ (2 ^ 8))
    (num : 2 ^ 8 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    (z = 0 \/ 1536 < y \/ m <= 148) /\
    (z = 0 \/ 2560 < y \/ 1023 * m <= 30783 + 93 * y) /\
    (z = 0 \/ 3584 < y \/ 1023 * m <= 30783 + 108 * y) /\
    (z = 0 \/ 4608 < y \/ 1023 * m <= 30783 + 123 * y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 8 J e jn en gd ed num sites low8 high8 2048
    (by decide) (udv emb low8 9 (by decide) (by decide +kernel)) split8
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 256 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  have top : S.U.natDegree = max (1024 * S.e.natDegree + 512) (1024 * a.natDegree) := f.top
  have hd : (linear emb high8).natDegree = 2048 := udv emb high8 11 uAS1.1 uAS1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  . by_cases out : S.e.natDegree = 0 \/ 1536 < S.U.natDegree
    . unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 1 79 1024 ((30783 + 79 * S.U.natDegree) / 1024)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  . by_cases out : S.e.natDegree = 0 \/ 2560 < S.U.natDegree
    . unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 2 93 1023 ((30783 + 93 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  . by_cases out : S.e.natDegree = 0 \/ 3584 < S.U.natDegree
    . unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 3 108 1023 ((30783 + 108 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  . by_cases out : S.e.natDegree = 0 \/ 4608 < S.U.natDegree
    . unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 4 123 1023 ((30783 + 123 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
theorem twin32x77 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y<=18688 \/ 23936<=y \/ 64*m<=262144+17*y \/ 1152*m<=8388608+164*y := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  have dh:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  by_cases lo:S.U.natDegree<=18688
  .left;unfold y;omega
  right
  by_cases hi:23936<=S.U.natDegree
  .left;unfold y;omega
  right
  let c:=S.U.natDegree/128
  have top:=f.top
  change S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree) at top
  by_cases plain:S.U.natDegree=128*S.e.natDegree+64
  .obtain ⟨M,wm,hb⟩:=f.uBPV76_32
   have pay:=bound M wm
   left;unfold m y;omega
  have eq:c=S.U.natDegree/128:=rfl
  have dc:max S.e.natDegree a.natDegree<=c:=by omega
  rcases pair32x77.pairCuts (s:=16*c) (d:=36*c) (m:=4) (r:=9) (t:=8)
    f dh (by decide) dc (by decide) (by decide) (by omega)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) with v|v
  .have hz:=bound _ (f.witness v)
   left;unfold m y;omega
  have hz:=bound _ (f.witness v)
  right;unfold m y;omega
theorem middleCut77 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^7)) (ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y<=6144 \/ 8192<=y \/ 2*m+2480<=y:=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases small:S.U.natDegree<=6144
 .left;omega
 right
 by_cases big:8192<=S.U.natDegree
 .left;omega
 right
 by_cases ep:0<S.e.natDegree
 .have hi:S.U.natDegree<=7936:=by omega
  by_cases d12:S.U.natDegree<=6400
  .have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+148*S.U.natDegree)/512) 12 148 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  by_cases d13:S.U.natDegree<=6912
  .have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+155*S.U.natDegree)/512) 13 155 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  by_cases d14:S.U.natDegree<=7424
  .have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+162*S.U.natDegree)/512) 14 162 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+169*S.U.natDegree)/512) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
  omega
 have ge:S.e.natDegree=0:=by omega
 by_cases t:S.U.natDegree=6656
 .have v:=bound _ (f.witness (f.uAg4 ge t))
  omega
 by_cases t:S.U.natDegree=7168
 .have v:=bound _ (f.witness (f.uAg5 ge t))
  omega
 have v:=bound _ (f.witness (f.uAg6 ge (by omega)))
 omega
namespace rect32x77
private theorem uA3D (xs:List BF64) :
 (linear emb xs).map jK = linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb) = C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
private theorem rect128 {F : Type} [Field F] [CharP F 2] {S : Source F}
    {a b c d A B C D T U : ℕ} (u : Axis S a b c d T) (v : Axis S A B C D U)
    (m n k r M j q : ℕ) (t : T = 2 ^ j * (k + 1)) (t' : U = q * (k + 1)) (odd : Odd q)
    (small : n < 2 ^ j) (rp : 0 < r) (rl : r <= S.ℓ)
    (high : m * (d + T) + n * (D + U) + k < (M + 1) * r)
    (count : (m * c + n * C + k + 1) * r < (m + 1) * (n + 1) * (k + 1)) : Cut S M := by
  apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
  rintro ⟨i, l, w, x⟩ ⟨i', l', w', x'⟩ eq
  simp only [t, t', mul_zero, add_zero, <- mul_assoc, <- add_mul] at eq
  have ex := congrArg (fun b : ℕ => b % (k + 1)) eq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at ex
  rw [ex] at eq
  replace eq := Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega) (Nat.add_right_cancel eq)
  have code : l.val * q ≡ l'.val * q [MOD 2 ^ j] := by
    have e := congrArg (fun b : ℕ => b % (2 ^ j)) eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at e
    exact e
  have ll := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
  rw [ll] at eq
  have ii := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ j) (Nat.add_right_cancel eq)
  ext <;> dsimp only <;> omega
private theorem axes_128 {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p : F[X]}
    (f : Frame S 128 16384 h l p) (hd : h.natDegree = 16384)
    (s c : ℕ) (pd : p.natDegree = S.e.natDegree + s) (sp : 0 < s) (cc : p.natDegree <= c) :
    Axis S 1 0 c 0 16384 /\ Axis S 0 128 0 (128 * S.e.natDegree) (128 * s) := by
  obtain ⟨a, b⟩ := f.u4e hd (by decide) c (by omega)
  have hn : h ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hd; omega
  have tt := f.top
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  rw [f.len] at pu pv
  exact ⟨⟨⟨1, one_ne_zero, natDegree_one, a⟩, ⟨h, hn, hd, b⟩⟩,
    ⟨⟨S.e ^ 128, pow_ne_zero _ f.en, by rw [natDegree_pow], pv⟩,
     ⟨S.U, f.un, by omega, pu⟩⟩⟩
set_option maxRecDepth 15000 in
theorem count77 {S : Source K} {p : K[X]}
    (f : Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
    ∃ M : ℕ, Witness S M /\
      (S.U.natDegree <= 16384 \/ 28672 <= S.U.natDegree \/ 64*M <= 262144 + 17*S.U.natDegree \/
       128*S.e.natDegree + 8192 <= S.U.natDegree) := by
  let η := (jK).comp emb
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<- Polynomial.map_pow]; exact f.redU.map (mapRingHom jK)
  let pL := p.map jK
  have raw : Frame A 128 16384 (linear η high5) (linear η low5) pL := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    . change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    . change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    . change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 16384; rw [natDegree_map, natDegree_map, f.jd]
    . change (S.U.map jK).natDegree = max (128 * (S.e.map jK).natDegree + 128 / 2) (128 * pL.natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne; obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have hd : (linear η high5).natDegree = 16384 := udv η high5 14 (by decide) (by decide +kernel)
  have hdl : (linear η low5).natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have copP : IsCoprime pL A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear η high5, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  . let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . by_cases lo : S.U.natDegree <= 16384
    . exact .inl lo
    right
    by_cases hi : 28672 <= S.U.natDegree
    . exact .inl hi
    right
    by_cases gap : 128*S.e.natDegree + 8192 <= S.U.natDegree
    . exact .inr gap
    left
    rw [<- nd]
    have top := raw.top
    have finish (ind : uvA.Independent128 A.e (A.e * linear η high5 + pL) (linear η low5)) :
        64*R.card <= 262144 + 17*A.U.natDegree :=
      uvA.uBCD75_128 raw rt hd ind
    by_cases ple : pL.natDegree <= A.e.natDegree
    . exact finish (umz.uAz7_128 η raw.en (by omega) (by omega) (by omega) (by omega))
    set c := A.U.natDegree / 128
    set s := pL.natDegree - A.e.natDegree
    have hs : 1 <= s /\ s < 64 /\ pL.natDegree = A.e.natDegree + s /\ A.U.natDegree = 128 * A.e.natDegree + 128*s := by omega
    have hc : c <= 223 := by omega
    obtain ⟨u,v⟩ := axes_128 raw hd s c hs.2.2.1 hs.1 (by omega)
    by_cases h4 : s = 8
    . have h := h4
      have cnt : (8*c + 15*0 + 1023 + 1)*48 < (8+1)*(15+1)*(1023+1) := by clear * - hc; omega
      have cut := rect128 u v 8 15 1023 48 ((132095 + 15*A.U.natDegree)/48) 4 (1) rfl (by omega) ⟨0,by omega⟩
        (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hs; omega) cnt
      have rc := ujy.cut_card cut rt
      omega
    by_cases h3 : s = 16 \/ s = 48
    . have h := h3
      have cnt : (8*c + 7*0 + 2047 + 1)*36 < (8+1)*(7+1)*(2047+1) := by clear * - hc; omega
      have cut := rect128 u v 8 7 2047 36 ((133119 + 7*A.U.natDegree)/36) 3 (s / 16) rfl (by omega) (by rcases h with h|h <;> [exact ⟨0,by omega⟩;exact ⟨1,by omega⟩])
        (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hs; omega) cnt
      have rc := ujy.cut_card cut rt
      omega
    by_cases h2 : s = 32
    . have h := h2
      have cnt : (8*c + 3*0 + 4095 + 1)*24 < (8+1)*(3+1)*(4095+1) := by clear * - hc; omega
      have cut := rect128 u v 8 3 4095 24 ((135167 + 3*A.U.natDegree)/24) 2 (1) rfl (by omega) ⟨0,by omega⟩
        (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hs; omega) cnt
      have rc := ujy.cut_card cut rt
      omega
    by_cases lt : s < 32
    . by_cases sf : s = 4
      . exact finish (umz.uAuI_128 η raw.en (by omega) (by omega))
      exact finish (umz.uAz7_128 η raw.en (by omega) (by omega) (by omega) (by omega))
    exact finish (umz.uAz7_hi_128 η raw.en hs.2.2.1 (by omega) (by rintro ⟨z,hz⟩;omega))
end rect32x77
theorem rectBand77 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ 4*z+8192<=y := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := rect32x77.count77 f
  have pay := bound M wm
  unfold y z m
  omega
namespace rect32x77
private theorem u4e_shift {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p h' p' : F[X]}
    (f : Frame S 128 16384 h l p) (hh' : AddPoly h') (ej' : S.J = S.e * h' + p')
    (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree <= c') :
    Packed S 1 0 c' (1 : F[X]) /\ Packed S 1 0 c' h' := by
  have e0 : Packed S 1 0 c' (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc'), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c' h' := by
    refine ⟨here S.e * C h' - here p', ?_, ?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact (here_deg S.e).trans (le_max_left _ _)))
        ((here_deg p').trans (le_max_right _ _))
    . intro R _ _ σ x y nil hJ hU he
      rw [ej', eval₂_add, eval₂_mul] at hJ
      simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
      change S.e.eval₂ σ x * (h'.eval₂ σ (x + y)) = _
      rw [hh' R σ x y]
      linear_combination hJ
  exact ⟨e0, e1⟩
private theorem add_poly_scale {F : Type} [Field F] [CharP F 2] (α : F) {q : F[X]} (hq : AddPoly q) :
    AddPoly (C α * q) := by
  intro R _ _ σ x y
  rw [eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_C, hq R σ x y, mul_add]
private theorem add_poly_add {F : Type} [Field F] [CharP F 2] {a b : F[X]} (ha : AddPoly a) (hb : AddPoly b) :
    AddPoly (a + b) := by
  intro R _ _ σ x y
  rw [eval₂_add, eval₂_add, eval₂_add, ha R σ x y, hb R σ x y]; ring
private theorem high5_split_32 {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    linear η high5 - (linear η umz.coc32) ^ 128 =
      linear η umz.coV32 + C (η umz.coa32) * linear η low5 + C (η umz.cob32) * linear η umz.coT32 := by
  have h1 : high5 = plus (plus (plus umz.coV32 (scale umz.coa32 low5)) (scale umz.cob32 umz.coT32))
      (shift 7 umz.coc32) := by decide +kernel
  have h2 : linear η high5 = linear η umz.coV32 + C (η umz.coa32) * linear η low5 +
      C (η umz.cob32) * linear η umz.coT32 + (linear η umz.coc32) ^ 128 := by
    let σ : BF64 →+* F[X] := C.comp η
    change ucw.leval σ high5 Polynomial.X = _
    rw [h1, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]
    rfl
  rw [h2, add_sub_cancel_right]
private theorem coc32_deg {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    (linear η umz.coc32).natDegree = 128 /\ (linear η umz.coc32).leadingCoeff = 1 := by
  have hd : (linear η umz.coc32).natDegree = 128 := udv η umz.coc32 7 (by decide) (by decide +kernel)
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, show (128 : ℕ) = 2 ^ 7 by decide, uek]
  have h1 : atIndex umz.coc32 7 = 1 := by decide +kernel
  rw [h1, map_one]
private theorem coc32_sub_X128_deg {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    (linear η umz.coc32 - Polynomial.X ^ 128).natDegree <= 64 := by
  have h1 : umz.coc32 = plus (plus (plus umz.coR032 (scale umz.cor032 low5)) (scale umz.cor132 umz.coT32))
      (shift 7 [1]) := by decide +kernel
  have h2 : linear η umz.coc32 - Polynomial.X ^ 128 =
      linear η umz.coR032 + C (η umz.cor032) * linear η low5 + C (η umz.cor132) * linear η umz.coT32 := by
    let σ : BF64 →+* F[X] := C.comp η
    have hs : linear η umz.coc32 = linear η umz.coR032 + C (η umz.cor032) * linear η low5 +
        C (η umz.cor132) * linear η umz.coT32 + Polynomial.X ^ 128 := by
      change ucw.leval σ umz.coc32 Polynomial.X = _
      rw [h1, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]
      simp [linear, ucw.leval, σ]
    rw [hs, add_sub_cancel_right]
  rw [h2]
  have d1 : (linear η umz.coR032).natDegree <= 16 := ujC η umz.coR032 4 (by decide)
  have d2 : (C (η umz.cor032) * linear η low5).natDegree <= 64 :=
    (natDegree_C_mul_le _ _).trans (udv η low5 6 unQ.1 unQ.2).le
  have d3 : (C (η umz.cor132) * linear η umz.coT32).natDegree <= 32 :=
    (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
private theorem uBPV75_32_s128_q8 (η : BF64 →+* L) (A : Source L) (pL T5 Q : L[X]) (α : L)
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset L) (rt : ujy.Joint A R)
    (hdl : (linear η low5).natDegree = 64) (hT5d : T5.natDegree = 128) (hT5def : T5 = linear η umz.coc32)
    (hepos : 0 < A.e.natDegree) (hU128 : A.U.natDegree = 128 * A.e.natDegree + 16384)
    (hpQ : pL = C α * T5 * A.e + Q) (hQ8 : Q.natDegree <= A.e.natDegree + 8) :
    R.card <= A.U.natDegree - 15360 := by
  obtain ⟨G, hG⟩ : ∃ q : L[X], q = A.U + C (α ^ 128) * A.e ^ 127 * A.J := ⟨_, rfl⟩
  have hGn : G ≠ 0 := by
    intro hGz
    have hdvd : A.e ∣ A.U := by
      refine ⟨C (α ^ 128) * A.e ^ 126 * A.J, ?_⟩
      have h0 : A.U = -(C (α ^ 128) * A.e ^ 127 * A.J) := eq_neg_of_add_eq_zero_left (hG ▸ hGz)
      rw [h0, CharTwo.neg_eq]; ring
    have hdvd2 : A.e ∣ A.e ^ A.ℓ := dvd_pow_self A.e (by rw [raw.len]; decide)
    have hu := raw.redU.isUnit_of_dvd' hdvd hdvd2
    have := natDegree_eq_zero_of_isUnit hu; omega
  have hGev : ∀ x ∈ R, G.eval x = 0 := by
    intro x hx; have := rt x hx
    rw [hG]; simp [eval_add, eval_mul, this.1, this.2.1]
  have hGdeg : G.natDegree <= A.U.natDegree - 15360 := by
    have hsp : linear η high5 - T5 ^ 128 =
        linear η umz.coV32 + C (η umz.coa32) * linear η low5 + C (η umz.cob32) * linear η umz.coT32 :=
      hT5def ▸ high5_split_32 η
    obtain ⟨B, hB⟩ : ∃ q : L[X], q = linear η high5 - T5 ^ 128 := ⟨_, rfl⟩
    have hBdeg : B.natDegree <= 64 := by
      rw [hB, hsp]
      have d1 : (linear η umz.coV32).natDegree <= 16 := ujC η umz.coV32 4 (by decide)
      have d2 : (C (η umz.coa32) * linear η low5).natDegree <= 64 := (natDegree_C_mul_le _ _).trans hdl.le
      have d3 : (C (η umz.cob32) * linear η umz.coT32).natDegree <= 32 :=
        (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have hGeq : G = (linear η low5 + C (α ^ 128) * B + C (α ^ 128 * α) * T5) * A.e ^ 128 +
        Q ^ 128 + C (α ^ 128) * A.e ^ 127 * Q := by
      rw [hG, raw.eu, raw.len, raw.ej, hpQ]
      have hpow : (C α * T5 * A.e + Q) ^ 128 = C (α ^ 128) * T5 ^ 128 * A.e ^ 128 + Q ^ 128 := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow, <- map_pow]
      rw [hpow, map_mul]
      have hsub : linear η high5 = B + T5 ^ 128 := by rw [hB]; ring
      rw [hsub]
      have h2 : (2 : L[X]) = 0 := CharTwo.two_eq_zero
      linear_combination C (α ^ 128) * T5 ^ 128 * A.e ^ 128 * h2
    rw [hGeq]
    have t1 : ((linear η low5 + C (α ^ 128) * B + C (α ^ 128 * α) * T5) * A.e ^ 128).natDegree <=
        128 * A.e.natDegree + 1024 := by
      have d0 : (linear η low5 + C (α ^ 128) * B + C (α ^ 128 * α) * T5).natDegree <= 128 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
          ((natDegree_C_mul_le _ _).trans (by omega)))
      refine natDegree_mul_le.trans ?_; rw [natDegree_pow]; omega
    have t2 : (Q ^ 128).natDegree <= 128 * A.e.natDegree + 1024 := by rw [natDegree_pow]; omega
    have t3 : (C (α ^ 128) * A.e ^ 127 * Q).natDegree <= 128 * A.e.natDegree + 1024 :=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])) le_rfl).trans (by omega))
    exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t3)).trans (by omega)
  have hRle : R.card <= G.natDegree := by
    by_contra! hlt; exact hGn (ujy.vanish_on G R hlt hGev)
  omega
private theorem uBPV75_32_s128_cut (A : Source L) (R : Finset L) (rt : ujy.Joint A R)
    (hlen : A.ℓ = 128) (hU128 : A.U.natDegree = 128 * A.e.natDegree + 16384)
    (c s' : ℕ)
    (m n k r j q : ℕ) (h1 : 16384 = 2 ^ j * (k + 1)) (h2 : 128 * s' = q * (k + 1))
    (hqodd : Odd q) (hn : n < 2 ^ j) (hrp : 0 < r) (hrl : r <= 128)
    (hcnt : (m * 0 + n * c + k + 1) * r < (m + 1) * (n + 1) * (k + 1))
    (uU : Axis A 0 128 0 (128 * A.e.natDegree) 16384)
    (vg : Axis A 1 128 c (128 * A.e.natDegree) (128 * s')) :
    R.card <= (m * A.U.natDegree + n * (A.U.natDegree - 16384 + 128 * s') + k) / r := by
  have cut := rect128 uU vg m n k r
    ((m * A.U.natDegree + n * (A.U.natDegree - 16384 + 128 * s') + k) / r)
    j q h1 h2 hqodd hn hrp (by omega)
    (by
      have heq : 128 * A.e.natDegree + 128 * s' = A.U.natDegree - 16384 + 128 * s' := by omega
      rw [<- hU128, heq]
      have hdm := Nat.div_add_mod (m * A.U.natDegree + n * (A.U.natDegree - 16384 + 128 * s') + k) r
      have hmod := Nat.mod_lt (m * A.U.natDegree + n * (A.U.natDegree - 16384 + 128 * s') + k) hrp
      nlinarith)
    hcnt
  exact ujy.cut_card cut rt
set_option maxRecDepth 13000 in
set_option maxHeartbeats 7500000 in
theorem split128 (η : BF64 →+* L) (A : Source L) (pL : L[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset L) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (c : ℕ) (hcdef : c = A.U.natDegree / 128) (hc : 128 <= c /\ c <= 223)
    (hp128 : pL.natDegree = A.e.natDegree + 128) (hU128 : A.U.natDegree = 128 * A.e.natDegree + 16384) :
    64*R.card <= 262144 + 17*A.U.natDegree \/
    1152*R.card <= 7340032 + 173*A.U.natDegree \/
    (23296 <= A.U.natDegree /\ 7*R.card <= 49151+A.U.natDegree) \/
    R.card <= A.U.natDegree - 15360 := by
  have finish_3x3 (ind : uvA.Independent128 A.e (A.e * linear η high5 + pL) (linear η low5)) :=
    uvA.uBCD75_128 raw rt hd ind
  have hepos : 0 < A.e.natDegree := by omega
  obtain ⟨T5, hT5def⟩ : ∃ q : L[X], q = linear η umz.coc32 := ⟨_, rfl⟩
  have hT5 := coc32_deg η
  have hT5d : T5.natDegree = 128 := hT5def ▸ hT5.1
  have hT5lc : T5.leadingCoeff = 1 := hT5def ▸ hT5.2
  have hT5n : T5 ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hT5d; omega
  obtain ⟨α, hα⟩ : ∃ x : L, x = pL.leadingCoeff / A.e.leadingCoeff := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ q : L[X], q = pL - C α * T5 * A.e := ⟨_, rfl⟩
  have hpQ : pL = C α * T5 * A.e + Q := by rw [hQdef]; ring
  have dQ_lt : Q.natDegree < A.e.natDegree + 128 := by
    have dmul : (C α * T5 * A.e).natDegree <= A.e.natDegree + 128 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle : Q.natDegree <= A.e.natDegree + 128 := by
      rw [hQdef]; exact (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0 : Q.coeff (A.e.natDegree + 128) = 0 := by
      rw [hQdef, coeff_sub, mul_assoc, coeff_C_mul, show A.e.natDegree + 128 = pL.natDegree by omega,
        coeff_natDegree, show pL.natDegree = (T5 * A.e).natDegree by rw [natDegree_mul hT5n raw.en]; omega,
        coeff_natDegree, leadingCoeff_mul, hT5lc, one_mul, hα,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en), sub_self]
    rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
    rw [hc0, natDegree_zero] at heq; omega
  by_cases hQ8 : Q.natDegree <= A.e.natDegree + 8
  . right; right; right; exact (uBPV75_32_s128_q8 η A pL T5 Q α raw R rt hdl hT5d hT5def hepos hU128 hpQ hQ8)
  set s' := Q.natDegree - A.e.natDegree
  have hs' : 9 <= s' /\ s' <= 127 /\ Q.natDegree = A.e.natDegree + s' := by omega
  by_cases h9b : 64 < s' /\ ¬ 16 ∣ s'
  . obtain ⟨p1, hp1def⟩ : ∃ q : L[X], q = pL - C α * Polynomial.X ^ 128 * A.e := ⟨_, rfl⟩
    have hp1_eq : p1 = C α * (T5 - Polynomial.X ^ 128) * A.e + Q := by rw [hp1def, hpQ]; ring
    have dp1 : p1.natDegree = A.e.natDegree + s' := by
      have hsubd : (T5 - Polynomial.X ^ 128).natDegree <= 64 := hT5def ▸ coc32_sub_X128_deg η
      have l : (C α * (T5 - Polynomial.X ^ 128) * A.e).natDegree <= A.e.natDegree + 64 :=
        natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans hsubd) le_rfl).trans (by omega))
      rw [hp1_eq, natDegree_add_eq_right_of_natDegree_lt (by omega), hs'.2.2]
    have hr_eq : A.e * linear η high5 + pL = (A.e * linear η high5 + p1) + C α * Polynomial.X ^ 128 * A.e := by
      rw [hp1def]; ring
    have ind := umz.indep128_shift α (umz.uAz7_hi_128 η raw.en dp1 (by omega) h9b.2)
    rw [<- hr_eq] at ind
    left; exact finish_3x3 ind
  by_cases h9ef : (32 < s' /\ s' < 64 /\ ¬ 16 ∣ s') \/ (8 < s' /\ s' < 32 /\ ¬ 4 ∣ s')
  . left; exact finish_3x3 (umz.uAz7_128_Q η α raw.en (hT5def ▸ hpQ) hs'.2.2 h9ef)
  obtain ⟨g, hgdef⟩ : ∃ q : L[X], q = C (α ^ 128) * (linear η high5 * A.e ^ 128) + A.U := ⟨_, rfl⟩
  have hg_deg : g.natDegree = 128 * A.e.natDegree + 128 * s' := by
    have hsp : linear η high5 - T5 ^ 128 =
        linear η umz.coV32 + C (η umz.coa32) * linear η low5 + C (η umz.cob32) * linear η umz.coT32 :=
      hT5def ▸ high5_split_32 η
    obtain ⟨B, hB⟩ : ∃ q : L[X], q = linear η high5 - T5 ^ 128 := ⟨_, rfl⟩
    have hBdeg : B.natDegree <= 64 := by
      rw [hB, hsp]
      have d1 : (linear η umz.coV32).natDegree <= 16 := ujC η umz.coV32 4 (by decide)
      have d2 : (C (η umz.coa32) * linear η low5).natDegree <= 64 := (natDegree_C_mul_le _ _).trans hdl.le
      have d3 : (C (η umz.cob32) * linear η umz.coT32).natDegree <= 32 :=
        (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have hgeq : g = (C (α ^ 128) * B + linear η low5) * A.e ^ 128 + Q ^ 128 := by
      rw [hgdef, raw.eu, raw.len, hpQ]
      have hpow : (C α * T5 * A.e + Q) ^ 128 = C (α ^ 128) * T5 ^ 128 * A.e ^ 128 + Q ^ 128 := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow, <- map_pow]
      rw [hpow]
      have hsub : linear η high5 = B + T5 ^ 128 := by rw [hB]; ring
      rw [hsub]
      have h2 : (2 : L[X]) = 0 := CharTwo.two_eq_zero
      linear_combination C (α ^ 128) * T5 ^ 128 * A.e ^ 128 * h2
    rw [hgeq]
    have l1 : ((C (α ^ 128) * B + linear η low5) * A.e ^ 128).natDegree <= 128 * A.e.natDegree + 64 := by
      have ha0 : (C (α ^ 128) * B + linear η low5).natDegree <= 64 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hBdeg) hdl.le)
      refine natDegree_mul_le.trans ?_; rw [natDegree_pow]; omega
    have l2 : (Q ^ 128).natDegree = 128 * A.e.natDegree + 128 * s' := by rw [natDegree_pow, hs'.2.2]; omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), l2]
  have hgn : g ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hg_deg; omega
  obtain ⟨p1_c, ph_c⟩ := raw.u4e hd (by decide) c (by omega)
  obtain ⟨_, _, pu_c, pv_c⟩ := raw.pack le_rfl
  rw [raw.len] at pu_c pv_c
  have pg0 : Packed A 1 128 c (A.e ^ 128) := by
    simpa only [one_mul, mul_zero, add_zero, zero_add] using p1_c.mul pv_c
  have pg1 : Packed A 1 128 c g := by
    rw [hgdef]; apply Packed.add
    . apply Packed.scale
      simpa only [mul_zero, add_zero, zero_add] using ph_c.mul pv_c
    . simpa only [one_mul, mul_zero, add_zero, zero_add] using p1_c.mul pu_c
  obtain ⟨vg, _⟩ : ∃ v : Axis A 1 128 c (128 * A.e.natDegree) (128 * s'), True :=
    ⟨⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pg0⟩, ⟨g, hgn, hg_deg, pg1⟩⟩, trivial⟩
  obtain ⟨uU, _⟩ : ∃ u : Axis A 0 128 0 (128 * A.e.natDegree) 16384, True :=
    ⟨⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pv_c⟩, ⟨A.U, raw.un, by omega, pu_c⟩⟩, trivial⟩
  by_cases hs64' : s' = 64
  . obtain ⟨uh, _⟩ := axes_128 raw hd 128 c hp128 (by decide) (by omega)
    by_cases sm : A.U.natDegree < 23296
    . right; left
      have inj : Function.Injective (fun z : Fin (4+1) × Fin (1+1) × Fin (0+1) × Fin (45*c+1) =>
            z.1.val * 16384 + z.2.1.val * (128*s') + z.2.2.1.val * 0 + z.2.2.2.val) := by
        have lim : 45*c < 8192 := by omega
        rw [hs64']
        rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
        dsimp only at eq
        have hi := i.isLt; have hi' := i'.isLt; have hl := l.isLt; have hl' := l'.isLt
        have hw := w.isLt; have hw' := w'.isLt; have hx := x.isLt; have hx' := x'.isLt
        clear * - lim eq hi hi' hl hl' hw hw' hx hx'
        ext <;> dsimp only <;> omega
      have cut : Cut A ((57344 + A.U.natDegree + 45*c)/9) :=
        grid uh vg (flat A) 4 1 0 (45*c) 9 _ (by decide) (by rw [raw.len]; decide)
          inj (by clear * - hU128 hs64';omega) (by omega)
      have rc := ujy.cut_card cut rt
      clear * - rc hcdef
      omega
    have hcnt : (3 * c + 1 * c + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1) := by clear * - hc; omega
    have cut := rect128 uh vg 3 1 8191 7 ((49151 + A.U.natDegree) / 7) 1 1 rfl (by omega) ⟨0, by omega⟩
      (by omega) (by omega) (by rw [raw.len]; omega) (by clear * - hlo hhi hU128 hs64'; omega) hcnt
    have rc := ujy.cut_card cut rt
    right; right; left; constructor <;> omega
  by_cases h32' : 32 ∣ s'
  . obtain ⟨q32, hq32⟩ := h32'
    have hqodd : Odd q32 := ⟨q32 / 2, by clear * - hq32 hs' hs64'; omega⟩
    have hs'le : s' <= 96 := by clear * - hq32 hs'; omega
    have hcnt : (36 * 0 + 3 * c + 4095 + 1) * 127 < (36 + 1) * (3 + 1) * (4095 + 1) := by clear * - hc; omega
    have rc := uBPV75_32_s128_cut A R rt raw.len hU128 c s'
      36 3 4095 127 2 q32 rfl (by omega) hqodd (by decide) (by decide) (by decide) hcnt uU vg
    left; clear * - rc hlo hhi hs'le; omega
  by_cases h16' : 16 ∣ s'
  . obtain ⟨q16, hq16⟩ := h16'
    have hqodd : Odd q16 := by
      by_contra ho
      have h2 : q16 % 2 = 0 := by by_contra h; refine ho ⟨q16 / 2, ?_⟩; omega
      refine h32' ⟨q16 / 2, ?_⟩; clear * - hq16 h2; omega
    have hs'le : s' <= 112 := by clear * - hq16 hs'; omega
    have hcnt : (27 * 0 + 7 * c + 2047 + 1) * 127 < (27 + 1) * (7 + 1) * (2047 + 1) := by clear * - hc; omega
    have rc := uBPV75_32_s128_cut A R rt raw.len hU128 c s'
      27 7 2047 127 3 q16 rfl (by omega) hqodd (by decide) (by decide) (by decide) hcnt uU vg
    left; clear * - rc hlo hhi hs'le; omega
  by_cases h8' : 8 ∣ s'
  . obtain ⟨q8, hq8⟩ := h8'
    have hs'64 : s' < 64 := by by_contra hge; refine h9b ⟨?_, h16'⟩; omega
    have hqodd : Odd q8 := by
      by_contra ho
      have h2 : q8 % 2 = 0 := by by_contra h; refine ho ⟨q8 / 2, ?_⟩; omega
      refine h16' ⟨q8 / 2, ?_⟩; clear * - hq8 h2; omega
    have hs'le : s' <= 56 := by clear * - hq8 hs'64; omega
    have hcnt : (35 * 0 + 11 * c + 1023 + 1) * 127 < (35 + 1) * (11 + 1) * (1023 + 1) := by clear * - hc; omega
    have rc := uBPV75_32_s128_cut A R rt raw.len hU128 c s'
      35 11 1023 127 4 q8 rfl (by omega) hqodd (by decide) (by decide) (by decide) hcnt uU vg
    left; clear * - rc hlo hhi hs'le; omega
  have hs'32 : s' < 32 /\ 4 ∣ s' := by
    have hlt64 : s' < 64 := by by_contra hge; refine h9b ⟨?_, h16'⟩; omega
    have hlt32 : s' < 32 := by by_contra hge; refine h9ef (.inl ⟨?_, hlt64, h16'⟩); omega
    have h4 : 4 ∣ s' := by by_contra hn4; refine h9ef (.inr ⟨?_, hlt32, hn4⟩); omega
    exact ⟨hlt32, h4⟩
  obtain ⟨q4, hq4⟩ := hs'32.2
  have hs'le : s' <= 28 := by clear * - hq4 hs'32; omega
  have hqodd : Odd q4 := by
    by_contra ho
    have h2 : q4 % 2 = 0 := by by_contra h; refine ho ⟨q4 / 2, ?_⟩; omega
    refine h8' ⟨q4 / 2, ?_⟩; clear * - hq4 h2; omega
  obtain ⟨h', hh'def⟩ : ∃ q : L[X], q = linear η high5 + C α * T5 := ⟨_, rfl⟩
  have hh' : AddPoly h' := by rw [hh'def, hT5def]; exact add_poly_add raw.high (add_poly_scale α (add_linear _ _))
  have ej' : A.J = A.e * h' + Q := by rw [raw.ej, hpQ, hh'def]; ring
  set c' := c - 96
  have hc' : c' <= 127 := by omega
  obtain ⟨p1', ph'⟩ := u4e_shift raw hh' ej' c' (by omega)
  obtain ⟨g', hg'def⟩ : ∃ q : L[X], q = C (α ^ 128) * (h' * A.e ^ 128) + A.U := ⟨_, rfl⟩
  have hg'_deg : g'.natDegree = 128 * A.e.natDegree + 128 * s' := by
    have hge : g' = g + C (α ^ 128 * α) * T5 * A.e ^ 128 := by
      rw [hg'def, hgdef, hh'def, map_mul]; ring
    have l2 : (C (α ^ 128 * α) * T5 * A.e ^ 128).natDegree <= 128 * A.e.natDegree + 128 :=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans hT5d.le) (by rw [natDegree_pow])).trans (by omega))
    rw [hge, natDegree_add_eq_left_of_natDegree_lt (by omega), hg_deg]
  have hg'n : g' ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hg'_deg; omega
  have pg0' : Packed A 1 128 c' (A.e ^ 128) := by
    simpa only [one_mul, mul_zero, add_zero, zero_add] using p1'.mul pv_c
  have pg1' : Packed A 1 128 c' g' := by
    rw [hg'def]; apply Packed.add
    . apply Packed.scale; simpa only [mul_zero, add_zero, zero_add] using ph'.mul pv_c
    . simpa only [one_mul, mul_zero, add_zero, zero_add] using p1'.mul pu_c
  obtain ⟨vg', _⟩ : ∃ v : Axis A 1 128 c' (128 * A.e.natDegree) (128 * s'), True :=
    ⟨⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pg0'⟩, ⟨g', hg'n, hg'_deg, pg1'⟩⟩, trivial⟩
  have hcnt : (38 * 0 + 12 * c' + 511 + 1) * 127 < (38 + 1) * (12 + 1) * (511 + 1) := by clear * - hc'; omega
  have rc := uBPV75_32_s128_cut A R rt raw.len hU128 c' s'
    38 12 511 127 5 q4 rfl (by omega) hqodd (by decide) (by decide) (by decide) hcnt uU vg'
  left; clear * - rc hlo hhi hs'le; omega
end rect32x77
namespace rect32x77
private def peak77 : BF64 := atIndex (shift 8 low5) 14
private def tail77 : List BF64 := (plus (shift 8 low5) (scale peak77 high5)).take 14
private theorem lead77 (η : BF64 →+* L) :
    linear η low5 ^ 256 = C (η peak77) * linear η high5 + linear η tail77 := by
  have h : shift 8 low5 = plus (scale peak77 high5) tail77 := by decide +kernel
  have eq := congrArg (fun v => leval (C.comp η : BF64 →+* L[X]) v Polynomial.X) h
  try dsimp only at eq
  rw [lshift,lplus,lscale] at eq
  exact eq
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 13000 in
theorem spur77 (η : BF64 →+* L) (A : Source L) (pL : L[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset L) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (c : ℕ) (hcdef : c = A.U.natDegree / 128) (hc : 128 <= c /\ c <= 223)
    (hp64 : pL.natDegree = A.e.natDegree + 64) (hU64 : A.U.natDegree = 128 * A.e.natDegree + 8192)
    (α : L) (Q : L[X]) (hp : pL = C α * linear η low5 * A.e + Q)
    (dq : Q.natDegree = A.e.natDegree + 48) :
    64*R.card <= 262144+17*A.U.natDegree := by
  obtain ⟨u,v⟩ := axes_128 raw hd 64 c hp64 (by decide) (by omega)
  obtain ⟨a0,ah⟩ := raw.u4e hd (by decide) c (by omega)
  obtain ⟨_,_,pu,pv⟩ := raw.pack le_rfl
  rw [raw.len] at pu pv
  let h := linear η high5
  let g := A.U ^ 2 + C (α ^ 256 * η peak77) * (h * A.e ^ 256)
  have pg : Packed A 1 256 c g := by
    apply Packed.add
    . simpa only [one_mul,mul_zero,add_zero,zero_add,one_pow] using a0.mul (pu.pow 2)
    . apply Packed.scale
      simpa only [one_mul,mul_zero,add_zero,zero_add,<- pow_mul] using ah.mul (pv.pow 2)
  have p0 : Packed A 1 256 c (A.e ^ 256) := by
    simpa only [one_mul,mul_zero,add_zero,zero_add,<- pow_mul] using a0.mul (pv.pow 2)
  have dg : g.natDegree = 256*A.e.natDegree + 12288 := by
    have eg : g = (linear η low5 ^ 2 + C (α ^ 256) * linear η tail77) * A.e^256 + Q^256 := by
      have ep : pL ^ 256 = C (α ^ 256) * (linear η low5 ^ 256) * A.e^256 + Q^256 := by
        rw [hp, show (256:ℕ) = 2^8 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow, <- map_pow]
      have hu : A.U ^ 2 = linear η low5 ^ 2 * A.e^256 + pL^256 := by
        rw [raw.eu,raw.len,add_pow_char _ _ 2,mul_pow,<- pow_mul,<- pow_mul]
      unfold g h
      rw [hu,ep,lead77 η,map_mul]
      have hz : (2 : L[X]) = 0 := CharTwo.two_eq_zero
      linear_combination C (α ^ 256) * C (η peak77) * linear η high5 * A.e^256 * hz
    have dd : (linear η low5 ^ 2 + C (α ^ 256) * linear η tail77).natDegree <= 8192 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (ujC η tail77 13 ?_)))
      . rw [natDegree_pow,hdl];decide
      . exact List.length_take_le _ _
    rw [eg,natDegree_add_eq_right_of_natDegree_lt, natDegree_pow]
    . omega
    . refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add dd le_rfl)) ?_
      rw [natDegree_pow,natDegree_pow]
      omega
  have gn : g ≠ 0 := by intro he; rw [he,natDegree_zero] at dg;omega
  have w : Axis A 1 256 c (256*A.e.natDegree) 12288 :=
    ⟨⟨_,pow_ne_zero 256 raw.en,by rw [natDegree_pow],p0⟩,⟨_,gn,dg,pg⟩⟩
  have inj : Function.Injective (fun z : Fin (4+1) × Fin (1+1) × Fin (1+1) × Fin (4095+1) =>
      z.1.val*16384+z.2.1.val*(128*64)+z.2.2.1.val*12288+z.2.2.2.val) := by
    clear * -
    rintro ⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
    dsimp only at eq
    have hi := i.isLt; have hi' := i'.isLt; have hj := j.isLt; have hj' := j'.isLt
    have hl := l.isLt; have hl' := l'.isLt; have hx := x.isLt; have hx' := x'.isLt
    have el : l.val = l'.val := by omega
    rw [el] at eq
    ext <;> dsimp only <;> omega
  have cut := grid u v w 4 1 1 4095 15 ((65535+3*A.U.natDegree)/15) (by decide)
    (by rw [raw.len];decide) inj (by clear * - hU64;omega) (by clear * - hc;omega)
  have rc := ujy.cut_card cut rt
  clear * - rc hlo hhi
  omega
set_option maxHeartbeats 3200000 in
private theorem split64 (η : BF64 →+* L) (A : Source L) (pL : L[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset L) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (c : ℕ) (hcdef : c = A.U.natDegree / 128) (hc : 128 <= c /\ c <= 223)
    (hp64 : pL.natDegree = A.e.natDegree + 64) (hU64 : A.U.natDegree = 128 * A.e.natDegree + 128 * 64) :
    64*R.card <= 262144+17*A.U.natDegree \/
    (A.U.natDegree <= 21504 /\ 24*R.card <= 51000+9*A.U.natDegree /\ 1408*R.card<=10260480+183*A.U.natDegree) \/
    (21505 <= A.U.natDegree /\ A.U.natDegree <= 23167 /\ 1408*R.card<=10260480+183*A.U.natDegree) \/
    (23168 <= A.U.natDegree /\ 1152*R.card<=8241152+164*A.U.natDegree) := by
  obtain ⟨L5, hL5⟩ : ∃ q : L[X], q = linear η low5 := ⟨_, rfl⟩
  have hL5d : L5.natDegree = 64 := hL5 ▸ hdl
  have l5n : L5 ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hL5d; omega
  obtain ⟨α, hα⟩ : ∃ x : L, x = pL.leadingCoeff / (L5.leadingCoeff * A.e.leadingCoeff) := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ q : L[X], q = pL - C α * L5 * A.e := ⟨_, rfl⟩
  have hp : pL = C α * L5 * A.e + p1 := by rw [hp1]; ring
  have dp1_lt : p1.natDegree < A.e.natDegree + 64 := by
    have dmul : (C α * L5 * A.e).natDegree <= A.e.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle : p1.natDegree <= A.e.natDegree + 64 := by
      rw [hp1]; exact (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0 : p1.coeff (A.e.natDegree + 64) = 0 := by
      rw [hp1, coeff_sub, mul_assoc, coeff_C_mul, show A.e.natDegree + 64 = pL.natDegree by omega,
        coeff_natDegree, show pL.natDegree = (L5 * A.e).natDegree by rw [natDegree_mul l5n raw.en]; omega,
        coeff_natDegree, leadingCoeff_mul, hα,
        div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en)), sub_self]
    rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
    rw [hc0, natDegree_zero] at heq; omega
  by_cases hp1_lo : p1.natDegree <= A.e.natDegree + 32
  . obtain ⟨h', hh'def⟩ : ∃ q : L[X], q = linear η high5 + C α * L5 := ⟨_, rfl⟩
    have hh' : AddPoly h' := by rw [hh'def]; exact add_poly_add raw.high (add_poly_scale α (hL5 ▸ raw.low))
    have ej' : A.J = A.e * h' + p1 := by rw [raw.ej, hp, hh'def]; ring
    have dh' : h'.natDegree = 16384 := by
      have l : (C α * L5).natDegree <= 64 := (natDegree_C_mul_le _ _).trans hL5d.le
      rw [hh'def]; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
    have h'n : h' ≠ 0 := by intro hz; rw [hz, natDegree_zero] at dh'; omega
    set c' := c - 32
    obtain ⟨a0, b0⟩ := u4e_shift raw hh' ej' c' (by omega)
    obtain ⟨_, v⟩ := axes_128 raw hd 64 c hp64 (by decide) (by omega)
    have step (u' : Axis A 1 0 c' 0 16384) :
        64*R.card <= 262144+17*A.U.natDegree \/
        (A.U.natDegree <= 21504 /\ 24*R.card <= 51000+9*A.U.natDegree /\ 1408*R.card<=10260480+183*A.U.natDegree) \/
        (21505 <= A.U.natDegree /\ A.U.natDegree <= 23167 /\ 1408*R.card<=10260480+183*A.U.natDegree) \/
        (23168 <= A.U.natDegree /\ 1152*R.card<=8241152+164*A.U.natDegree) := by
      have inj (m k : ℕ) (hk : k < 8192) :
          Function.Injective (fun z : Fin (m + 1) × Fin 2 × Fin 1 × Fin (k + 1) =>
            z.1.val * 16384 + z.2.1.val * 8192 + z.2.2.1.val * 0 + z.2.2.2.val) := by
        rintro ⟨i, l, w, x⟩ ⟨i', l', w', x'⟩ eq
        dsimp only at eq
        have hi := i.isLt; have hi' := i'.isLt; have hl := l.isLt; have hl' := l'.isLt
        have hw := w.isLt; have hw' := w'.isLt; have hx := x.isLt; have hx' := x'.isLt
        ext <;> dsimp only <;> omega
      by_cases h21 : A.U.natDegree <= 23167
      . have cut : Cut A ((5 * 16384 + A.U.natDegree + 55 * c') / 11) :=
          grid u' v (flat A) 5 1 0 (55 * c') 11 _ (by decide) (by rw [raw.len]; decide)
            (by simpa using inj 5 (55 * c') (by omega))
            (by omega) (by omega)
        have rc := ujy.cut_card cut rt
        by_cases h215 : A.U.natDegree <= 21504
        . rcases g32.split64_to_sig η A pL raw R rt hd hdl hlo hhi hp64 (by omega) α p1 (hL5 ▸ hp) hp1_lo with h64 | ⟨α', β', P, B, cs, hPdeg, hBd, hlow, heq_cs, hcs6, hQad, hQdeg, hpLeq⟩
          . exact Or.inl h64
          . obtain ⟨a78, b78, ht⟩ := gap32c.height78 η α' β' P hPdeg hlow cs heq_cs hcs6
            have h24 := rect32d78.rareGrid78 raw rt hd hdl hp64 hlo h215 hQad hQdeg hBd hpLeq a78 b78 ht
            exact Or.inr (Or.inl ⟨h215, h24, by omega⟩)
        . exact Or.inr (Or.inr (Or.inl ⟨by omega, h21, by omega⟩))
      have cut : Cut A ((4 * 16384 + A.U.natDegree + 36 * c') / 9) :=
        grid u' v (flat A) 4 1 0 (36 * c') 9 _ (by decide) (by rw [raw.len]; decide)
          (by simpa using inj 4 (36 * c') (by omega))
          (by omega) (by omega)
      have rc := ujy.cut_card cut rt
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    exact step ⟨⟨1, one_ne_zero, natDegree_one, a0⟩, ⟨h', h'n, dh', b0⟩⟩
  . set s1 := p1.natDegree - A.e.natDegree
    have hp' : pL = C α * linear η low5 * A.e + p1 := hL5 ▸ hp
    left
    by_cases e48 : s1 = 48
    . exact spur77 η A pL raw R rt hd hdl hlo hhi c hcdef hc hp64 hU64 α p1 hp' (by omega)
    have hs1 : p1.natDegree = A.e.natDegree + s1 /\ 32 < s1 /\ s1 < 64 /\ ¬ 16 ∣ s1 := by
      refine ⟨by omega, by omega, by omega, ?_⟩; rintro ⟨t, ht⟩; omega
    exact uvA.uBCD75_128 raw rt hd (umz.uAz7_64_128 η α raw.en hp' hs1.1 (by omega) hs1.2.2.1 hs1.2.2.2)
end rect32x77
namespace rect32x77
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4600000 in
theorem cover77 {S : Source K} {p : K[X]}
    (f : Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
    ∃ M : ℕ, Witness S M /\
      (S.U.natDegree<=16384 \/ 28672<=S.U.natDegree \/ 64*M<=262144+17*S.U.natDegree \/ (S.U.natDegree=128*S.e.natDegree+16384 /\ 1152*M<=7340032+173*S.U.natDegree) \/ (23296<=S.U.natDegree /\ 7*M<=49151+S.U.natDegree) \/ (S.U.natDegree=128*S.e.natDegree+16384 /\ M+15360<=S.U.natDegree) \/ (S.U.natDegree=128*S.e.natDegree+24576 /\ 9*M<=73727+S.U.natDegree) \/ (S.U.natDegree=128*S.e.natDegree+8192 /\ S.U.natDegree<=21504 /\ 24*M<=51000+9*S.U.natDegree /\ 1408*M<=10260480+183*S.U.natDegree) \/ (S.U.natDegree=128*S.e.natDegree+8192 /\ 21505<=S.U.natDegree /\ S.U.natDegree<=23167 /\ 1408*M<=10260480+183*S.U.natDegree) \/ (S.U.natDegree=128*S.e.natDegree+8192 /\ 23168<=S.U.natDegree /\ 1152*M<=8241152+164*S.U.natDegree)) := by
  by_cases short : S.U.natDegree < 128*S.e.natDegree + 8192
  . obtain ⟨M,hw,hm⟩ := count77 f
    exact ⟨M, hw, by omega⟩
  let η := (jK).comp emb
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<- Polynomial.map_pow]; exact f.redU.map (mapRingHom jK)
  let pL := p.map jK
  have raw : Frame A 128 16384 (linear η high5) (linear η low5) pL := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    . change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    . change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    . change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 16384; rw [natDegree_map, natDegree_map, f.jd]
    . change (S.U.map jK).natDegree = max (128 * (S.e.map jK).natDegree + 128 / 2) (128 * pL.natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne; obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have hd : (linear η high5).natDegree = 16384 := udv η high5 14 (by decide) (by decide +kernel)
  have hdl : (linear η low5).natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have copP : IsCoprime pL A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear η high5, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  . let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . by_cases lo : S.U.natDegree <= 16384
    . exact .inl lo
    right
    by_cases hi : 28672 <= S.U.natDegree
    . exact .inl hi
    right
    have top := raw.top
    set c := A.U.natDegree / 128
    set s := pL.natDegree - A.e.natDegree
    have hs : 64 <= s /\ s < 224 /\ pL.natDegree = A.e.natDegree + s /\ A.U.natDegree = 128*A.e.natDegree+128*s := by omega
    have hc : 128 <= c /\ c <= 223 := by omega
    by_cases first : s = 64
    . have q := split64 η A pL raw R rt hd hdl (by omega) (by omega) c rfl hc (by omega) (by omega)
      rcases q with h|h|h|h
      . left;omega
      . right;right;right;right;right;left;omega
      . right;right;right;right;right;right;left;omega
      . right;right;right;right;right;right;right;omega
    by_cases mid : s = 128
    . have q := split128 η A pL raw R rt hd hdl (by omega) (by omega) c rfl hc (by omega) (by omega)
      rcases q with h|h|h|h
      . left; omega
      . right;left;omega
      . right;right;left;omega
      . right;right;right;left;omega
    obtain ⟨u,v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by omega)
    by_cases last : s = 192
    . have cnt : (4*c + 1*0 + 8191 + 1)*9 < (4+1)*(1+1)*(8191+1) := by clear * - hc;omega
      have cut := rect128 u v 4 1 8191 9 ((73727+A.U.natDegree)/9) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by decide) (by decide) (by rw [raw.len];decide) (by clear * - hs;omega) cnt
      have rc := ujy.cut_card cut rt
      right;right;right;right;left;omega
    left
    by_cases h16 : ¬ 16 ∣ s
    . have r := uvA.uBCD75_128 raw rt hd (umz.uAz7_hi_128 η raw.en hs.2.2.1 (by omega) h16)
      omega
    push Not at h16
    obtain ⟨q,hq⟩ := h16
    by_cases hodd : Odd q
    . have cnt : (8*c + 7*0 + 2047 + 1)*36 < (8+1)*(7+1)*(2047+1) := by clear * - hc; omega
      have cut := rect128 u v 8 7 2047 36 ((133119+7*A.U.natDegree)/36) 3 q rfl (by omega) hodd
        (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hs;omega) cnt
      have rc := ujy.cut_card cut rt
      omega
    have ev : q % 2 = 0 := by by_contra he;exact hodd ⟨q/2,by omega⟩
    have od : Odd (q/2) := ⟨q/4,by omega⟩
    have cnt : (8*c + 3*0 + 4095 + 1)*24 < (8+1)*(3+1)*(4095+1) := by clear * - hc; omega
    have cut := rect128 u v 8 3 4095 24 ((135167+3*A.U.natDegree)/24) 2 (q/2) rfl (by omega) od
      (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hs;omega) cnt
    have rc := ujy.cut_card cut rt
    omega
end rect32x77
theorem coverBand77 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ 1152*m<=7340032+173*y \/ (23296<=y /\ 7*m<=49151+y) \/ (y=4*z+16384 /\ m+15360<=y) \/ (y=4*z+24576 /\ 9*m<=73727+y) \/ (y=4*z+8192 /\ y<=23167 /\ 1408*m<=10260480+183*y) \/ (y=4*z+8192 /\ 23168<=y /\ 1152*m<=8241152+164*y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := rect32x77.cover77 f
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | h | h | h | h | h | h | h | h
  . left;omega
  . right;left;omega
  . right;right;left;omega
  . right;right;right;left;omega
  . right;right;right;right;left;omega
  . right;right;right;right;right;left;omega
  . right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;right;omega
theorem coverBand78 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y<=16384 \/ 28672<=y \/ 64*m<=262144+17*y \/ (y=4*z+16384 /\ 1152*m<=7340032+173*y) \/ (23296<=y /\ 7*m<=49151+y) \/ (y=4*z+16384 /\ m+15360<=y) \/ (y=4*z+24576 /\ 9*m<=73727+y) \/ (y=4*z+8192 /\ y<=21504 /\ 24*m<=51000+9*y) \/ (y=4*z+8192 /\ 21505<=y /\ y<=23167 /\ 1408*m<=10260480+183*y) \/ (y=4*z+8192 /\ 23168<=y /\ 1152*m<=8241152+164*y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M -> Mass (A.secondG B) U sites <= (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := rect32x77.cover77 f
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | h | h | h | h | h | h | h | h
  . left;omega
  . right;left;omega
  . right;right;left;omega
  . right;right;right;left;omega
  . right;right;right;right;left;omega
  . right;right;right;right;right;left;omega
  . right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;right;left;omega
  . right;right;right;right;right;right;right;right;right;omega
section
open ufC
namespace rect32x77
set_option maxHeartbeats 3500000 in
private theorem limit64 (η : BF64 →+* L) (A : Source L) (pL : L[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset L) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (c : ℕ) (hcdef : c = A.U.natDegree / 128) (hc : 128 <= c /\ c <= 223)
    (hp64 : pL.natDegree = A.e.natDegree + 64) (hU64 : A.U.natDegree = 128 * A.e.natDegree + 128 * 64) :
    64*R.card <= 262144+17*A.U.natDegree \/
    (∀ i, (hasseD i A.J A.e).natDegree <= 2*A.e.natDegree+32) := by
  obtain ⟨L5, hL5⟩ : ∃ q : L[X], q = linear η low5 := ⟨_, rfl⟩
  have hL5d : L5.natDegree = 64 := hL5 ▸ hdl
  have l5n : L5 ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hL5d; omega
  obtain ⟨α, hα⟩ : ∃ x : L, x = pL.leadingCoeff / (L5.leadingCoeff * A.e.leadingCoeff) := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ q : L[X], q = pL - C α * L5 * A.e := ⟨_, rfl⟩
  have hp : pL = C α * L5 * A.e + p1 := by rw [hp1]; ring
  have dp1_lt : p1.natDegree < A.e.natDegree + 64 := by
    have dmul : (C α * L5 * A.e).natDegree <= A.e.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle : p1.natDegree <= A.e.natDegree + 64 := by
      rw [hp1]; exact (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0 : p1.coeff (A.e.natDegree + 64) = 0 := by
      rw [hp1, coeff_sub, mul_assoc, coeff_C_mul, show A.e.natDegree + 64 = pL.natDegree by omega,
        coeff_natDegree, show pL.natDegree = (L5 * A.e).natDegree by rw [natDegree_mul l5n raw.en]; omega,
        coeff_natDegree, leadingCoeff_mul, hα,
        div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en)), sub_self]
    rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
    rw [hc0, natDegree_zero] at heq; omega
  by_cases hp1_lo : p1.natDegree <= A.e.natDegree + 32
  . right
    intro i
    let m := linear η high5 + C α * linear η low5
    let q := p1
    have sm : Sparse m := by
      apply (ueW η high5).add
      intro n hn nz
      rw [coeff_C_mul] at nz
      exact ueW η low5 n hn (right_ne_zero_of_mul nz)
    have zeroL (v:List BF64):(linear η v).coeff 0=0:=by
      by_contra ne
      obtain ⟨j,hj⟩:=usv η v 0 ne
      exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
    have mz : m.coeff 0 = 0 := by unfold m;rw [coeff_add,coeff_C_mul,zeroL,zeroL,mul_zero,add_zero]
    have eq : A.J=m*A.e+q := by unfold m q;rw [raw.ej,hp,hL5];ring
    by_cases v:A.e.natDegree<=q.natDegree
    .have hh:=umB.uBDe sm mz eq v i
     change q.natDegree<=A.e.natDegree+32 at hp1_lo
     omega
    let M:=m+Polynomial.X
    let Q:=q+Polynomial.X*A.e
    have qd:Q.natDegree=1+A.e.natDegree:=by
     have v1:(Polynomial.X*A.e).natDegree=1+A.e.natDegree:=by rw[natDegree_mul X_ne_zero raw.en,natDegree_X]
     unfold Q
     rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
    have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
    have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
    have eq':A.J=M*A.e+Q:=by
     unfold M Q
     rw[eq]
     linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*A.e)
    have hh:=umB.uBDe MM MZ eq' (by omega) i
    omega
  . set s1 := p1.natDegree - A.e.natDegree
    have hp' : pL = C α * linear η low5 * A.e + p1 := hL5 ▸ hp
    left
    by_cases e48 : s1 = 48
    . exact spur77 η A pL raw R rt hd hdl hlo hhi c hcdef hc hp64 hU64 α p1 hp' (by omega)
    have hs1 : p1.natDegree = A.e.natDegree + s1 /\ 32 < s1 /\ s1 < 64 /\ ¬ 16 ∣ s1 := by
      refine ⟨by omega, by omega, by omega, ?_⟩; rintro ⟨t, ht⟩; omega
    exact uvA.uBCD75_128 raw rt hd (umz.uAz7_64_128 η α raw.en hp' hs1.1 (by omega) hs1.2.2.1 hs1.2.2.2)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3100000 in
theorem pass77 {S : Source K} {p : K[X]}
    (f : Frame S 128 16384 (linear emb high5) (linear emb low5) p)
    (lo : 16384 < S.U.natDegree) (hi : S.U.natDegree < 28672)
    (gap : S.U.natDegree = 128*S.e.natDegree+8192) :
    ∃ M : ℕ, Witness S M /\ (64*M <= 262144+17*S.U.natDegree \/
      ∀ i, (hasseD i (S.J.map jK) (S.e.map jK)).natDegree <= 2*S.e.natDegree+32) := by
  let η := (jK).comp emb
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<- Polynomial.map_pow]; exact f.redU.map (mapRingHom jK)
  let pL := p.map jK
  have raw : Frame A 128 16384 (linear η high5) (linear η low5) pL := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    . change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    . change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    . change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 16384; rw [natDegree_map, natDegree_map, f.jd]
    . change (S.U.map jK).natDegree = max (128 * (S.e.map jK).natDegree + 128 / 2) (128 * pL.natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne; obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have hd : (linear η high5).natDegree = 16384 := udv η high5 14 (by decide) (by decide +kernel)
  have hdl : (linear η low5).natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have copP : IsCoprime pL A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear η high5, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  . let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . have top := raw.top
    set c := A.U.natDegree / 128
    have hc : 128 <= c /\ c <= 223 := by omega
    rcases limit64 η A pL raw R rt hd hdl (by omega) (by omega) c rfl hc (by omega) (by omega) with h|h
    . left;omega
    . right;rw [<- ne];exact h
end rect32x77
theorem cashBand77 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=512\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)-> min H 2048=32->
    y = 4*z+8192 -> 16384<y -> y<28672 ->
    64*Mass (A.secondG B) U sites<=262144+17*y \/ 4096<=d:=by
 intro U y z H reb hh gap lo big
 have hj:j=5:=by
  have hp:((2^j:ℕ):ℤ)=32:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^5:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 have ld: (linear emb low5).natDegree=64:=udv emb low5 6 unQ.1 unQ.2
 have hd: (linear emb high5).natDegree=16384:=udv emb high5 14 (by decide) (by decide +kernel)
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) ld split5
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change Frame S 128 16384 (linear emb high5) (linear emb low5) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 5 J e gd ed (linear emb low5) (linear emb high5) ld split5
  change U.natDegree=max (64+4*B.den.natDegree) (128*(J+linear emb high5*e).natDegree) at dx
  have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  have eq:linear emb high5*(S.e-e)=J+linear emb high5*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high5*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high5≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high5*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 obtain ⟨M,wm,h⟩:=rect32x77.pass77 f (by unfold y at lo;omega) (by unfold y at big;omega)
  (by unfold y z at gap;omega)
 rcases h with h|h
 .left
  have m:Mass (A.secondG B) U sites<=(M:ℤ):=bound M wm
  unfold y
  omega
 right
 apply reb 4096 (.inr rfl) (by omega)
 intro i
 have hi:=h i
 rw[ej,de] at hi
 rw[de] at dz
 have hh0:H=32:=by unfold H;norm_num
 change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 unfold z at gap ⊢
 omega
end
theorem usJ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,uA2h _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_ ⟩
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact coverBand77 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact rectBand77 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  exact middleCut77 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=10:=uoB _ 10 hh
  subst j
  have gd':A.secondG B=(J^2)^(2^9):=by rw[<-pow_mul];exact gd
  have ed':B.den=(e^2)^(2^9):=by rw[<-pow_mul];exact ed
  have num':2^9*(J^2).natDegree=524288+B.den.natDegree:=by
   rw[natDegree_pow]
   omega
  exact (joint512_75 A B (J^2) (e^2) (pow_ne_zero _ jn) (pow_ne_zero _ en) gd' ed' num' sites).1
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact twin32x77 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_76 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_76 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  exact joint256_76 A B J e jn en gd ed num sites
 .intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:2048<=(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 .intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:512<=(2^j:ℕ):=by exact_mod_cast large
  have c:512*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 .intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:256<=(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 .intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:128<=(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=5504
  .left;omega
  right
  by_cases tl:7424<S.U.natDegree
  .left;omega
  right
  refine ⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.uAu3 (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
    (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=7040
  .left;omega
  right
  have refine75 (M:ℕ) (w:Witness S M):
    Mass (A.secondG B) U sites<=(M:ℤ) /\
     (20*M<=11*S.U.natDegree -> 256*Mass (A.secondG B) U sites<=36793+129*(U.natDegree:ℤ) /\ (S.U.natDegree<=12288 \/ 256*Mass (A.secondG B) U sites<=33826+129*(U.natDegree:ℤ))):=by
   refine ⟨bound M w,?_⟩
   intro wm
   have hh:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let cx:=S.U.natDegree/128
   let Bx:=(16384+57*cx+57*S.U.natDegree)/114
   have step:=f.ujm sep hh w cx (57*cx) 57 114 Bx (by unfold cx;omega)
    (by unfold cx;omega) (by unfold Bx cx;omega) (by decide) (by decide)
    (by unfold Bx;omega) (by omega)
   have claim:=bound Bx step
   constructor
   .unfold Bx cx at claim;omega
   by_cases sm3:S.U.natDegree<=12288
   .exact .inl sm3
   right
   let Cx:=(16384+62*cx+62*S.U.natDegree)/124
   have finalStep:=f.ujm sep hh step cx (62*cx) 62 124 Cx (by unfold cx;omega)
    (by unfold Bx cx;omega) (by unfold Cx cx;omega) (by decide) (by decide)
    (by unfold Cx;omega) (by omega)
   have estimate:=bound Cx finalStep
   unfold Cx cx at estimate
   omega
  by_cases sm2:S.U.natDegree<=8384
  .right
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.uAu3 (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
     (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.ujm sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=refine75 B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree<=8384:=sm2
  by_cases far:32768<=S.U.natDegree
  .left
   let boundFar75:=S.J.natDegree
   have jd:=f.jd
   have cut:Cut S boundFar75:=by
    refine ⟨1,by decide,S.J,f.jn,by unfold boundFar75;omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound boundFar75 (f.witness cut)
   unfold boundFar75 at v
   omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  by_cases ub8832:S.U.natDegree<=8832
  .let M:=(16384+207+S.U.natDegree)/3
   have cut:=f.u1E hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.ujm sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=refine75 _ u2
   unfold B1 at v
   omega
  by_cases ub15744:S.U.natDegree<=15744
  .let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=refine75 _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree<=18560
  .have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=refine75 _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  by_cases small73:S.U.natDegree<20992
  .let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=refine75 _ u1
   unfold B0 at v
   omega
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd u0 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=refine75 _ u1
  unfold B0 at v
  omega
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  by_cases hi:S.U.natDegree<=2304
  .obtain ⟨M,q,w⟩:=u57.uCY9 f sep hi
   have l:=bound M q
   omega
  omega
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2304
  .left;omega
  right
  have refine75 (M:ℕ) (w:Witness S M):
    Mass (A.secondG B) U sites<=(M:ℤ) /\
     (20*M<=11*S.U.natDegree -> 512*Mass (A.secondG B) U sites<=18237+257*(U.natDegree:ℤ)):=by
   refine ⟨bound M w,?_⟩
   intro wm
   have hh:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
   let cx:=S.U.natDegree/256
   let Bx:=(8192+115*cx+115*S.U.natDegree)/230
   have step:=f.ujm sep hh w cx (115*cx) 115 230 Bx (by unfold cx;omega)
    (by unfold cx;omega) (by unfold Bx cx;omega) (by decide) (by decide)
    (by unfold Bx;omega) (by omega)
   have claim:=bound Bx step
   unfold Bx cx at claim
   omega
  by_cases far:32768<=S.U.natDegree
  .left
   let boundFar75:=S.J.natDegree
   have jd:=f.jd
   have cut:Cut S boundFar75:=by
    refine ⟨1,by decide,S.J,f.jn,by unfold boundFar75;omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound boundFar75 (f.witness cut)
   unfold boundFar75 at v
   omega
  right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases mid69:S.U.natDegree<=2560
  .obtain ⟨B0,u1,pay69⟩:=f.uDQF hd sep (by omega) mid69
   have v:=refine75 _ u1
   omega
  by_cases ub3072:S.U.natDegree<=3072
  .have u0:=f.witness (unL.uAea emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=refine75 _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree<=9344
  .have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=refine75 _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree<=10880
  .have u0:=f.witness (unL.uBCC emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=refine75 _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=refine75 _ u1
  unfold B0 at v
  omega
 .intro hh lo
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200<=S.U.natDegree
  .left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  let M:=(16834+S.U.natDegree)/3
  have cut:=f.u1E hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness cut)
  unfold M at v
  omega
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree<=12736
  .left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.u8T hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree<=14016
  .left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.u8T hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree<=15104
  .left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.u8T hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree<=15744
  .left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.u8T hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree<=18560
  .left
   have v:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
   omega
  right
  omega
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree<=3072
  .left
   omega
  right
  by_cases l9344:S.U.natDegree<=9344
  .left
   have v:=bound _ (f.witness (unL.uAHQ emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree<=10880
  .left
   have v:=bound _ (f.witness (unL.uBCC emb f (by omega) (by omega)))
   omega
  right
  omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree<=768
  .left
   have v:=bound _ (f.witness (unL.uC85 emb f (by omega)))
   have v1:S.U.natDegree=256 -> Mass (A.secondG B) U sites<=1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (uCOU _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree<=3840
  .left
   have v:=bound _ (f.witness (unL.uC86 emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree<=6144
  .left
   have v:=bound _ (f.witness (unL.uC87 emb f (by omega) (by omega)))
   omega
  right
  omega
 .intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree<=512
  .left
   have v:=bound _ (f.single (by omega) (by omega) (uA0A _))
   omega
  right
  by_cases l1024:S.U.natDegree<=1024
  .left
   have v:=bound _ (f.witness (utN.uDCW emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree<=1536
  .left
   have v:=bound _ (f.witness (uk4.uApJ emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree<=2560
  .left
   by_cases ep:0<S.e.natDegree
   .have v:=bound _ (f.witness (uk4.uApJ emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (utN.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree<=3584
  .left
   by_cases ep:0<S.e.natDegree
   .have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (u1Z.cut83 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree<=4608
  .left
   by_cases ep:0<S.e.natDegree
   .have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   .have v:=bound _ (f.witness (utN.rank84 emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (u1Z.cut84 emb f (by omega) (by omega) miss))
   omega
  right
  omega
 .intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree<=1024
  .left
   have v:=bound _ (f.single (by omega) (by omega) (uA0B _))
   omega
  right
  by_cases l2048:S.U.natDegree<=2048
  .left
   have v:=bound _ (f.witness (utN.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree<=3072
  .left
   have v:=bound _ (f.witness (uk4.uApK emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree<=4096
  .left
   by_cases ep:0<S.e.natDegree
   .have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
 .intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact ⟨uA2e A B J e jn en gd ed num sites, uCRJ A B J e jn en gd ed num sites⟩
 .intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uCRL A B J e jn en gd ed num sites
 .intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=1408
  .left;omega
  right
  by_cases high:7104<=S.U.natDegree
  .left;omega
  right
  by_cases flat:S.U.natDegree=2048 /\ S.e.natDegree=0
  .left;constructor <;> omega
  right
  obtain ⟨M,mw,ml⟩:=u57.uAA3 f sep (by omega) (by omega) (by exact fun hy hz=>flat ⟨hy,hz⟩)
  have pay:=bound M mw
  omega
 .intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2432
  .left;omega
  right
  by_cases bg:7040<S.U.natDegree
  .left;omega
  right
  obtain ⟨M,mw,ml⟩:=f.uA8y sep (by omega) (by omega)
  have pay:=bound M mw
  exact ⟨by omega,by omega,by omega⟩
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases sm:S.U.natDegree<=3072
  .left;omega
  right
  by_cases ub9344:S.U.natDegree<=9344
  .have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  right
  by_cases far:14336<=S.U.natDegree
  .right;omega
  left
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(10997+129*S.U.natDegree)/255
  have u1:=f.ujm sep hd u0 55 2805 129 255 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(12867+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (85*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by omega)
  have v:=bound _ u2
  unfold B1 at v
  omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases small:S.U.natDegree<=512
  .left;omega
  right
  by_cases y768:S.U.natDegree=768
  .left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 161 1 70 510 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1024:S.U.natDegree=1024
  .left
   by_cases ep:0<S.e.natDegree
   .have val:=bound _ (f.witness (ut4.pole70 emb f ep 210 2 77 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (utT.uDCV emb f (by omega) (by omega)))
   omega
  right
  by_cases y1280:S.U.natDegree=1280
  .left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 249 2 76 505 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1536:S.U.natDegree=1536
  .left
   by_cases ep:0<S.e.natDegree
   .have val:=bound _ (f.witness (ut4.pole70 emb f ep 316 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (u1Z.uBj5 emb f (by omega) (by omega)))
   omega
  right
  by_cases y1792:S.U.natDegree=1792
  .left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 350 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y2048:S.U.natDegree=2048
  .left
   by_cases ep:0<S.e.natDegree
   .have val:=bound _ (f.witness (ut4.pole70 emb f ep 422 4 91 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   by_cases miss:a.coeff 3=0
   .have val:=bound _ (f.witness (utN.rank74 emb f (by omega) (by omega) miss))
    omega
   have val:=bound _ (f.witness (u1Z.cut74 emb f (by omega) (by omega) miss))
   omega
  right
  by_cases big:7936<=S.U.natDegree
  .right;omega
  left
  have val:=bound _ (f.witness (ut4.span70 emb f (by omega) (by omega)))
  split at val <;> omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  .left;omega
  right
  by_cases high:8192<=S.U.natDegree
  .left;omega
  right
  have lower:6400<=S.U.natDegree:=by omega
  have upper:S.U.natDegree<=7936:=by omega
  refine ⟨by omega,?_⟩
  by_cases ep:0<S.e.natDegree
  .have val:=bound _ (f.witness (ut4.pole70 emb f ep ((S.U.natDegree-2000)/2) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases h:S.U.natDegree=6656
  .have val:=bound _ (f.witness (f.uAg4 ge h))
   omega
  by_cases h:S.U.natDegree=7168
  .have val:=bound _ (f.witness (f.uAg5 ge h))
   omega
  have val:=bound _ (f.witness (f.uAg6 ge (by omega)))
  omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  refine ⟨?_,?_,?_⟩
  .intro eq512
   have v:=bound _ (f.witness (uzx.uDCU emb f (by omega) (by omega)))
   omega
  .by_cases lo:S.U.natDegree<=768
   .left;omega
   right
   by_cases hi:4096<=S.U.natDegree
   .left;omega
   right
   by_cases ep:0<S.e.natDegree
   .left
    have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
    omega
   have e0:S.e.natDegree=0:=by omega
   by_cases q:S.U.natDegree<=1024
   .left
    have v:=bound _ (f.witness (utN.rank72 emb f e0 (by omega)))
    omega
   right
   refine ⟨by omega,?_⟩
   by_cases q3:S.U.natDegree=1536
   .left
    have v:=bound _ (f.witness (f.uCMz e0 q3))
    omega
   right
   by_cases q4:S.U.natDegree=2048
   .left
    by_cases miss:a.coeff 3=0
    .have v:=bound _ (f.witness (utN.rank74 emb f e0 (by omega) miss))
     omega
    have v:=bound _ (f.witness (u1Z.cut74 emb f e0 (by omega) miss))
    omega
   right
   by_cases q5:S.U.natDegree=2560
   .left
    have v:=bound _ (f.witness (f.uAzf e0 q5))
    omega
   right
   by_cases q6:S.U.natDegree=3072
   .left
    have v:=bound _ (f.witness (f.uCM0 e0 q6))
    omega
   right
   have v:=bound _ (f.witness (f.uAzg e0 (by omega)))
   omega
  .by_cases lo:S.U.natDegree<=3840
   .left;omega
   right
   by_cases hi:S.U.natDegree<=8192
   .left
    have v:=bound _ (f.witness (ut4.across emb f (by omega) hi))
    omega
   by_cases eq73:S.U.natDegree=8448
   .left
    have ep73:0<S.e.natDegree:=by omega
    have v:=bound _ (f.witness (ut4.pole70 emb f ep73 2960 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   right;omega
 .intro hh lim73
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases ep:0<S.e.natDegree
  .right
   have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
   omega
  left;omega
 .intro large
  by_cases hi:12<=j
  .left
   have big:(2:ℕ)^12<=2^j:=Nat.pow_le_pow_right (by decide) hi
   omega
  right
  have hp:j=11:=by
   by_contra b
   have small:(2:ℕ)^j<=2^10:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 11 J e jn en gd ed num sites low11 high11 256
   (by decide) (udv emb low11 12 (by decide) (by decide +kernel)) uDdG
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (8192*S.e.natDegree+4096) (8192*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<8192
  .left
   have v:=bound _ (f.single (by omega) (by omega) (uCOT _))
   omega
  right;omega
 .intro eq
  have hp:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree<=20928
  .left;omega
  right
  by_cases hi:32768<=S.U.natDegree
  .left;omega
  right
  have bot:20992<=S.U.natDegree:=by omega
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  have cc:128*c<=S.U.natDegree /\ S.U.natDegree<128*c+128:=by unfold c;omega
  constructor
  .have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16384+768+S.U.natDegree)/3
   have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(24576+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(16384+59*c+29*S.U.natDegree)/59
   have u2:=f.ujm sep hd u1 c (59*c) 29 59 B1 dc
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by omega)
   have h:=bound _ u2
   unfold B1 at h;omega
  by_cases h:25088<=S.U.natDegree
  .left;omega
  right
  have u:=f.witness (uAoE.uC8x emb f bot (by omega))
  have pay:=bound _ u
  omega
 .intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uA2f A B J e jn en gd ed num sites
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  constructor
  .obtain ⟨M,w,_,a1,a2⟩:=Frame.uBPV f
   have val:=bound _ w
   constructor
   .clear a2;omega
   .clear a1;omega
  .constructor
   .obtain ⟨M,w,h75⟩:=Frame.quadBound76 f
    have val:=bound _ w
    clear * - val dy dz h75
    omega
   .obtain ⟨M,w,h75⟩:=Frame.octBound77 f
    have val:=bound _ w
    clear * - val dy dz h75
    omega
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,h75⟩:=Frame.jointBoundC78 f
  have val:=bound _ w
  clear * - val dy dz h75
  omega
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact coverBand78 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  obtain ⟨M,w,t,_⟩:=Frame.uBPV f
  have val:=bound _ w
  omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  .left;omega
  right
  by_cases high:8448<=S.U.natDegree
  .right;omega
  left
  have hh73:S.U.natDegree<=8192:=by omega
  by_cases ep:0<S.e.natDegree
  .have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+176*S.U.natDegree)/512) 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases t:S.U.natDegree=6656
  .have v:=bound _ (f.witness (f.uAg4 ge t))
   omega
  by_cases t:S.U.natDegree=7168
  .have v:=bound _ (f.witness (f.uAg5 ge t))
   omega
  by_cases t:S.U.natDegree=7680
  .have v:=bound _ (f.witness (f.uAg6 ge t))
   omega
  have v:=bound _ (f.witness (ut4.uAsq emb f ge (by omega)))
  omega
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (Mass (A.secondG B) U sites)
    ((U.natDegree:ℤ)-4*(B.den.natDegree:ℤ)) (by omega) (by omega) (by omega)
    (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v2 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v2 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  exact joint512_75 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  exact joint128_75 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v3 A B J e jn en gd ed num sites
 .intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v4 A B J e jn en gd ed num sites
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
