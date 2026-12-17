import ProximityPrize.SubmissionBinaryLower.FourthPoleCapture48
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
section

/-- Number of x-degree tests at ordinate k. Extra is zero in the flat case,
    or 2072 when the rational quadratic shift is needed. -/
def height (e extra k:ℕ):ℕ:=
  if k≤13537 then 5180*e else ((109125+extra-5*k)*e+4)/8

def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j

abbrev Rows (e extra top:ℕ):=(Σk:Fin 21826,Fin (height e extra k)) × Fin (top+1)

private def ant (e extra k:ℤ):=(2*(109129+extra)-5*(k-1))*k*e

theorem height_sum (e extra:ℕ):
    2*(∑k∈Finset.range 21826,height e extra k)≤(183188628+2072*extra)*e:=by
  have p: ∑k∈Finset.range 13538,height e extra k=13538*(5180*e):=by
    calc _ = ∑ _k∈Finset.range 13538,5180*e:=by
          refine Finset.sum_congr rfl fun k hk=>?_
          rw [Finset.mem_range] at hk
          simp [height,show k≤13537 by omega]
       _=_:=by simp
  have t:16*(∑k∈Finset.Ico 13538 21826,(height e extra k:ℤ)) ≤
      ant e extra (21826:ℕ)-ant e extra (13538:ℕ):=by
    rw [←Finset.sum_Ico_sub (fun k:ℕ=> ant e extra k) (show 13538≤21826 by decide),Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk=>?_
    rw [Finset.mem_Ico] at hk
    have d:8*(height e extra k)≤(109125+extra-5*k)*e+4*e:=by
      unfold height
      rw [ite_eq_right (by omega)]
      by_cases ze:e=0
      · simp [ze]
      omega
    have fit:5*k≤109125+extra:=by omega
    zify [fit] at d
    unfold ant
    push_cast
    linarith only [d]
  rw [←Finset.sum_range_add_sum_Ico (height e extra) (show 13538≤21826 by decide),p]
  zify
  unfold ant at t
  push_cast at t
  linarith only [t]

theorem card_bound (e extra top:ℕ):
    2*Fintype.card (Rows e extra top)≤((183188628+2072*extra)*e)*(top+1):=by
  rw [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,←mul_assoc]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
  exact Nat.mul_le_mul_right _ (height_sum e extra)

theorem index_mem (e extra E H k a:ℕ)
    (lo:1048575*k≤ E)
    (nz:E< a+1048575*k)
    (even:(a+H*k)%2=0)
    (cap:a+1048575*k≤ E+10360*e)
    (tilt:13537< k→4*(a+1048575*k)≤4*E+(109125+extra-5*k)*e):
    ∃ j:Fin (height e extra k),index E H k j=a:=by
  refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
  · unfold height
    split
    · omega
    specialize tilt (by omega)
    omega
  · unfold index
    simp only
    omega

end
section
open B6402MissedFibres

/-- At the earliest maximal bad D-weight, all smaller Y-indices lose D-weight
    and all larger Y-indices lose w-weight. -/
structure Corner (Q:K[X][X]) (w D k a:ℕ):Prop where
  nz:Q.coeff k≠0
  deg:(Q.coeff k).natDegree=a
  left: ∀j,j< k→Q.coeff j≠0→(Q.coeff j).natDegree+D*j< a+D*k
  right: ∀j,k< j→Q.coeff j≠0→(Q.coeff j).natDegree+w*j< a+w*k

omit [CharP K 2] in
theorem top_product (P R:K[X]) (m n:ℕ) (pc:P.natDegree≤ m) (rc:R.natDegree≤ n):
    (P*R).coeff (m+n)=P.coeff m*R.coeff n:=by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (m,n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  · intro x hx ne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h:m< x.1
    · rw [coeff_eq_zero_of_natDegree_lt (pc.trans_lt h),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (rc.trans_lt (show n< x.2 by
      by_contra! h2
      exact ne (Prod.ext (by omega) (by omega)))),mul_zero]

omit [CharP K 2] in
theorem euler (R:K[X]) (j:ℕ):(X*R.derivative).coeff j=R.coeff j*j:=by
  cases j with
  | zero=>simp
  | succ j=>rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

omit [CharP K 2] in
theorem euler_cap (R:K[X]):(X*R.derivative).natDegree≤ R.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [euler,coeff_eq_zero_of_natDegree_lt hj,zero_mul]

theorem parity (f h Q:K[X][X]) (w D H k a:ℕ)
    (corner:Corner Q w D k a)
    (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H)
    (hc:∀j,h.coeff j≠0→(h.coeff j).natDegree+D*j≤ H)
    (fc:∀j,f.coeff j≠0→(f.coeff j).natDegree+D*j+1≤ H+D)
    (f0:(f.coeff 0).natDegree+1≤ H+w)
    (f1:f.coeff 1=(h.coeff 0).derivative)
    (eq:flow f h Q=0):
    (a+H*k)%2=0:=by
  have x:(X*((h*dXBi Q).coeff k)).coeff (H+a)=
      (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*a:=by
    rw [coeff_mul h (dXBi Q),Finset.mul_sum,finsetSum_coeff,
      Finset.sum_eq_single_of_mem (0,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))]
    · simp only [coeff_dXBi]
      rw [mul_left_comm,top_product _ _ _ _ hd.le ((euler_cap _).trans corner.deg.le),
        euler,←hd,←corner.deg,coeff_natDegree,coeff_natDegree,mul_assoc]
    · intro i hi ne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
      rw [coeff_dXBi,mul_left_comm]
      by_cases p:h.coeff i.1=0
      · simp [p]
      by_cases r:Q.coeff i.2=0
      · simp [r]
      have jl:i.2< k:=by
        by_contra! h2
        exact ne (Prod.ext (by omega) (by omega))
      have c:=hc i.1 p
      have l:=corner.left i.2 jl r
      apply coeff_eq_zero_of_natDegree_lt
      refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_left (euler_cap _) _) ?_)
      rw [←hi,mul_add] at l
      omega
  have y:(X*((f*Q.derivative).coeff k)).coeff (H+a)=
      (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*H*k:=by
    cases k with
    | zero=>
      simp only [mul_coeff_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one,mul_zero]
      by_cases r:Q.coeff 1=0
      · simp [r]
      apply coeff_eq_zero_of_natDegree_lt
      have l:=corner.right 1 (by decide) r
      simp only [mul_zero,mul_one,add_zero] at l
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X]
      have b:=natDegree_mul_le (p:=f.coeff 0) (q:=Q.coeff 1)
      omega
    | succ k=>
      rw [coeff_mul f Q.derivative,Finset.mul_sum,finsetSum_coeff,
        Finset.sum_eq_single_of_mem (1,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
      · simp only [f1,coeff_derivative,←Nat.cast_succ]
        rw [←mul_assoc,←mul_assoc,coeff_mul_natCast,
          top_product _ _ _ _ ((euler_cap _).trans hd.le) corner.deg.le,
          euler,←hd,←corner.deg,coeff_natDegree,coeff_natDegree]
        ring
      · intro i hi ne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
        rw [coeff_derivative,←Nat.cast_succ,←mul_assoc,←mul_assoc,coeff_mul_natCast]
        by_cases p:f.coeff i.1=0
        · simp [p]
        by_cases r:Q.coeff (i.2+1)=0
        · simp [r]
        suffices ((X*f.coeff i.1)*Q.coeff (i.2+1)).natDegree< H+a by
          rw [coeff_eq_zero_of_natDegree_lt this,zero_mul]
        refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_)
        rw [natDegree_X]
        by_cases z:i.1=0
        · rw [z]
          have l:=corner.right (i.2+1) (by omega) r
          rw [show i.2=k+1 by omega,mul_add w _ 1,mul_one] at l
          rw [show i.2=k+1 by omega]
          omega
        have jl:i.2+1< k+1:=by
          by_contra! h2
          exact ne (Prod.ext (by omega) (by omega))
        have c:=fc i.1 p
        have l:=corner.left _ jl r
        rw [mul_add D i.2 1,mul_one,←hi,mul_add] at l
        omega
  have fin:=congrArg (fun F:K[X][X]=> (X*F.coeff k).coeff (H+a)) eq
  simp only [flow,coeff_add,mul_add,x,y,coeff_zero,mul_zero] at fin
  have mul:(h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*((a+H*k:ℕ):K)=0:=by
    push_cast
    rw [mul_add,←mul_assoc]
    exact fin
  exact Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K 2 _).mp
    ((mul_eq_zero.mp mul).resolve_left (mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
      (leadingCoeff_ne_zero.mpr corner.nz))))

end
end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
omit [CharP K 2] in
theorem front (Q:K[X][X]) (D:ℕ) (_nz:Q≠0) (good:ℕ→ Prop)
    (some:∃j,Q.coeff j≠0∧good j):
    ∃ k,Q.coeff k≠0∧good k ∧
      (∀ j,Q.coeff j≠0→ good j→(Q.coeff j).natDegree+D*j≤(Q.coeff k).natDegree+D*k) ∧
      (∀ j,j< k→Q.coeff j≠0→ good j→(Q.coeff j).natDegree+D*j<(Q.coeff k).natDegree+D*k):=by
  let S:=Q.support.filter good
  let f (j:ℕ):=(Q.coeff j).natDegree+D*j
  have sn:S.Nonempty:=by
    obtain ⟨j,h,g⟩:=some
    exact ⟨j,Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,g⟩⟩
  obtain ⟨j,hj,mj⟩:=Finset.exists_max_image S f sn
  have ex:∃l,l∈S∧f l=f j:=⟨j,hj,rfl⟩
  let k:=Nat.find ex
  have km:=Nat.find_spec ex
  change k∈S∧f k=f j at km
  obtain ⟨ks,kg⟩:=Finset.mem_filter.mp km.1
  refine ⟨k,mem_support_iff.mp ks,kg,?_,?_⟩
  · intro l n g
    exact (mj l (Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩)).trans km.2.ge
  · intro l lt n g
    have e:l∈S:=Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩
    exact lt_of_le_of_ne ((mj l e).trans km.2.ge) (fun eq=>Nat.find_min ex lt ⟨e,eq.trans km.2⟩)

def Cap (D B:ℕ) (Q:K[X][X]):Prop:=
  ∀ j,Q.coeff j≠0→(Q.coeff j).natDegree+D*j≤ B

namespace Cap
omit [CharP K 2]
variable {D B E a:ℕ} {P Q:K[X][X]}

theorem weight (c:Cap D B Q):weightedSupportDegree Q D≤ B:=by
  unfold weightedSupportDegree
  apply Finset.sup_le
  intro i hi
  exact c i (mem_support_iff.mp hi)

theorem of_weight (h:weightedSupportDegree Q D≤ B):Cap D B Q:=
  fun i hi=> (coeffWeight_le_of_ne Q D i hi).trans h

theorem at_coeff (c:Cap D B Q) {i j:ℕ} (h:(Q.coeff i).coeff j≠0):j+D*i≤ B:=by
  have nz:Q.coeff i≠0:=by intro he;simp [he] at h
  exact (Nat.add_le_add_right (le_natDegree_of_ne_zero h) _).trans (c i nz)

theorem of_coeff (c:∀i j,(Q.coeff i).coeff j≠0→ j+D*i≤ B):Cap D B Q:=by
  intro i hi
  exact c i _ (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)

theorem mono (c:Cap D B Q) (h:B≤ E):Cap D E Q:=fun i hi=>(c i hi).trans h

theorem zero:Cap D B (0:K[X][X]):=by simp [Cap]
theorem const (p:K[X]) (h:p.natDegree≤ B):Cap D B (C p):=by
  intro i hi
  by_cases z:i=0
  · simpa only [z,coeff_C_zero,mul_zero,add_zero] using h
  · exact (hi (by simp [coeff_C,z])).elim

theorem one:Cap D 0 (1:K[X][X]):=by
  simpa only [C_1] using (const (D:=D) (1:K[X]) (show (1:K[X]).natDegree≤0 by simp))

theorem mul (p:Cap D B P) (q:Cap D E Q):Cap D (B+E) (P*Q):=by
  by_cases h:P=0
  · rw [h,zero_mul];exact zero
  by_cases g:Q=0
  · rw [g,mul_zero];exact zero
  exact of_weight ((weightedSupportDegree_mul_le _ _ _ h g).trans (Nat.add_le_add p.weight q.weight))

theorem pow (p:Cap D B P) (m:ℕ):Cap D (m*B) (P^m):=by
  induction m with
  | zero=>rw [pow_zero,zero_mul];exact one
  | succ m ih=>rw [pow_succ,Nat.succ_mul];exact ih.mul p

theorem add (p:Cap D B P) (q:Cap D B Q):Cap D B (P+Q):=by
  apply of_coeff
  intro i j h
  by_contra! hi
  have z:(P.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (p.at_coeff hz)
  have w:(Q.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (q.at_coeff hz)
  simp [z,w] at h

theorem sum {I:Type} {S:Finset I} {f:I→ K[X][X]} (c:∀i∈S,Cap D B (f i)):
    Cap D B (∑i∈S,f i):=by
  apply of_coeff
  intro i j h
  by_contra! hi
  rw [finsetSum_coeff,finsetSum_coeff] at h
  apply h
  refine Finset.sum_eq_zero fun l hl=>?_
  by_contra hz
  exact (not_le_of_gt hi) ((c l hl).at_coeff hz)

end Cap

omit [CharP K 2] in
theorem bad_corner (Q:K[X][X]) (w e E:ℕ) (ep:0< e) (bad:¬Cap w E Q):
    ∃ k a,Corner Q w (w+e) k a∧E< a+w*k ∧
      (∀ j,Q.coeff j≠0→E<(Q.coeff j).natDegree+w*j →
        (Q.coeff j).natDegree+(w+e)*j≤ a+(w+e)*k):=by
  have nz:Q≠0:=by intro z;rw [z] at bad;exact bad Cap.zero
  unfold Cap at bad
  push Not at bad
  obtain ⟨k,kn,kg,m,l⟩:=front Q (w+e) nz (fun j=>E<(Q.coeff j).natDegree+w*j) bad
  refine ⟨k,_,⟨kn,rfl,?_,?_⟩,kg,m⟩
  · intro j h q
    by_cases hj:E<(Q.coeff j).natDegree+w*j
    · exact l j h q hj
    have el:=Nat.mul_le_mul_left e h.le
    rw [add_mul,add_mul]
    omega
  · intro j h q
    by_cases hj:E<(Q.coeff j).natDegree+w*j
    · have el:=Nat.mul_lt_mul_of_pos_left h ep
      have max:=m j q hj
      rw [add_mul,add_mul] at max
      omega
    omega

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
omit [CharP K 2]
theorem first_product (h P:K[X][X]) (H D j:ℕ)
    (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap D H h)
    (pn:P.coeff j≠0) (l:∀i,i< j→P.coeff i≠0 →
       (P.coeff i).natDegree+D*i<(P.coeff j).natDegree+D*j):
    ((h*P).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
  rw [coeff_mul h P,finsetSum_coeff,Finset.sum_eq_single_of_mem (0,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))]
  · rw [top_product _ _ _ _ hd.le le_rfl,←hd,coeff_natDegree,coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (leadingCoeff_ne_zero.mpr pn)
  · intro i hi ne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    by_cases p:h.coeff i.1=0
    · simp [p]
    by_cases r:P.coeff i.2=0
    · simp [r]
    have jl:i.2< j:=by
      by_contra! h2
      exact ne (Prod.ext (by omega) (by omega))
    have c:=hc i.1 p
    have q:=l i.2 jl r
    rw [show D*j=D*i.1+D*i.2 by rw [←mul_add,hi]] at q
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))

theorem first_quotient (h P Q R:K[X][X]) (u:K[X]) (w D H B k a:ℕ)
    (corner:Corner Q w D k a)
    (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap D H h)
    (un:u≠0) (eq:C u*Q=h*P+R)
    (rc:Cap D B R) (rb:B< u.natDegree+a+D*k):k≤ P.natDegree:=by
  have n:((C u*Q).coeff k).coeff (u.natDegree+a)≠0:=by
    rw [coeff_C_mul,←corner.deg,coeff_mul_degree_add_degree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr un) (leadingCoeff_ne_zero.mpr corner.nz)
  have dn:((h*P).coeff k).coeff (u.natDegree+a)≠0:=by
    have r:(R.coeff k).coeff (u.natDegree+a)=0:=by by_contra! nz;exact (not_le_of_gt rb) (rc.at_coeff nz)
    rw [eq,coeff_add,coeff_add,r,add_zero] at n
    exact n
  have p:P≠0:=by intro z;simp [z] at dn
  have some: ∃i,P.coeff i≠0∧True:=⟨P.natDegree,by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr p,trivial⟩
  obtain ⟨j,pj,_,m,l⟩:=front P D p (fun _=>True) some
  have c:Cap D ((P.coeff j).natDegree+D*j) P:=fun i h=>m i h trivial
  have b:=(hc.mul c).at_coeff dn
  have rn:(R.coeff j).coeff (H+(P.coeff j).natDegree)=0:=by
    by_contra! nz
    have v:=rc.at_coeff nz
    omega
  have t:=first_product h P H D j hn hd hc pj (fun i r n=>l i r n trivial)
  have z:((C u*Q).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
    rw [eq,coeff_add,coeff_add,rn,add_zero]
    exact t
  rw [coeff_C_mul] at z
  have q:Q.coeff j≠0:=by intro r;simp [r] at z
  have e:=(le_natDegree_of_ne_zero z).trans natDegree_mul_le
  by_contra! lo
  have r:=corner.left j ((le_natDegree_of_ne_zero pj).trans_lt lo) q
  omega

/-- After clearing denominators the source is divisible by a power of h,
    up to a weighted tail. The quotient has a controlled Y degree. -/
def Truncation (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
  ∀ L:ℕ,L<2072 → ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0 ∧
    C u*Q=h^(2072-L)*P+R∧P.natDegree≤13537+extra+4*L ∧
    Cap D B R∧B+(L+1)*e≤ u.natDegree+E+23897*e

theorem tilt_index (h Q:K[X][X]) (w e H E k a extra:ℕ)
    (ep:0< e) (corner:Corner Q w (w+e) k a)
    (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
    (tc:Truncation h Q (w+e) E e extra)
    (kb:k≤21825) (cap:a+(w+e)*k≤ E+23897*e):
    4*(a+w*k)≤4*E+(109125+extra-5*k)*e:=by
  let σ:=E+23897*e-(a+(w+e)*k)
  have high:k*e≤21825*e:=Nat.mul_le_mul_right _ kb
  have eq:σ+(a+w*k)+k*e=E+23897*e:=by
    dsimp only [σ]
    rw [add_mul,mul_comm e k] at cap ⊢
    omega
  have sum:k*e≤(13537+extra)*e+4*σ:=by
    by_cases big:2072*e≤σ
    · rw [add_mul]
      omega
    let L:=σ/e
    have ll:L<2072:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
    have em:L*e≤σ:=Nat.div_mul_le_self _ _
    have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
    obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
    have pw:(h^(2072-L)).coeff 0=(h.coeff 0)^(2072-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
    have hn':(h^(2072-L)).coeff 0≠0:=by
      rw [pw]
      exact pow_ne_zero _ hn
    have hd':((h^(2072-L)).coeff 0).natDegree=(2072-L)*H:=by
      rw [pw,natDegree_pow,hd]
    have b:B< u.natDegree+a+(w+e)*k:=by
      rw [add_mul,mul_comm e k]
      omega
    have kk:=first_quotient _ _ Q _ u _ _ _ B _ _ corner hn' hd' (hc.pow _) un ea rc b
    have z:=Nat.mul_le_mul_right e (kk.trans pc)
    rw [add_mul,mul_assoc] at z
    omega
  rw [Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 109125,add_mul 13537] at *
  omega

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
/-- A rational affine or quadratic correction of the slope variable.
    The numerator A has Y-degree ≤1+β and the residual loses e in D-weight. -/
structure Shift (f h:K[X][X]) (D H e β:ℕ) where
  u:K[X]
  A:K[X][X]
  δ:K[X][X]
  un:u≠0
  eq:C u*f=δ+A*h
  ac:Cap D (u.natDegree+(D-1)) A
  dc:Cap D (u.natDegree+H+(D-1-e)) δ
  ad:A.natDegree≤1+β
  dd:δ.natDegree≤5+β

private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
  ∃P R:K[X][X],Q=h^(s-L)*P+R∧P.natDegree≤ J+β*s+4*L∧Cap D B R

section
omit [CharP K 2]
private theorem emptyPart {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
  ⟨0,0,by simp,by simp,Cap.zero⟩

private theorem sumPart {h:K[X][X]} {D s J B β L:ℕ}
    {I:Type} {S:Finset I} {f:I→ K[X][X]}
    (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
  induction S using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact emptyPart
  | @insert i S hn ih=>
    obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
    obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
    refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
    rw [Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]

private theorem castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
  rw [← C_eq_natCast]
  apply Cap.const
  rw [← C_eq_natCast,natDegree_C]

private theorem castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by
  rw [← C_eq_natCast,natDegree_C]

private theorem lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
    (gs:g.natDegree+j≤ J) (dd:δ.natDegree≤5+β) (ad:A.natDegree≤1+β)
    (hd:h.natDegree≤4) (js:j≤ s) (lj:l≤ j) (ll:l≤ L):
    (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree≤ J+β*s+4*L:=by
  refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
  have c:(C u^(s-j)).natDegree=0:=by rw [natDegree_pow,natDegree_C,mul_zero]
  have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree≤
      g.natDegree+l*(5+β)+(j-l)*(1+β):=by
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
    exact natDegree_mul_le.trans (by rw [c,zero_add])
  rw [castdeg,add_zero]
  refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
  have βb:=Nat.mul_le_mul_right β js
  zify [lj,ll] at gs βb ⊢
  linarith only [gs,βb]

private theorem highCost {W D B H U e s j l L:ℕ}
    (de:e≤ D-1) (js:j≤ s) (lj:l≤ j) (ll:L< l) (gb:B+j*(D-1)≤ W):
    (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H ≤
      W+s*H+s*U-(L+1)*e:=by
  apply Nat.le_sub_of_add_le
  have b:=Nat.mul_le_mul_right e ll
  zify [js,lj,de] at b gb ⊢
  linarith only [b,gb]

private theorem termPart {f h g:K[X][X]} {W D H e s j J β L:ℕ}
    (t:Shift f h D H e β)
    (hc:Cap D H h) (hd:h.natDegree≤4) (de:e≤ D-1) (js:j≤ s) (ls:L≤ s)
    (gs:g.natDegree+j≤ J) (gb:∀i,g.coeff i≠0→(g.coeff i).natDegree+D*i+j*(D-1)≤ W):
    Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
  have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
    rw [map_pow,←t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw [←pow_add,Nat.sub_add_cancel js]]
    ring
  rw [form,add_pow,Finset.mul_sum,Finset.sum_mul]
  apply sumPart
  intro l hl
  have lj:l≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  by_cases ll:l≤ L
  · refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
       lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
    have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw [←pow_add,←pow_add];congr 1;omega
    rw [mul_pow,add_zero]
    calc _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
         _=_:=by rw [cp];ring
  · by_cases gz:g=0
    · simp only [gz,mul_zero,zero_mul];exact emptyPart
    have ww:j*(D-1)≤ W:=by
      have c:=gb g.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
      omega
    have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
    refine ⟨0,_,by rw [mul_zero,zero_add],by simp,?_⟩
    have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
      (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (castcap D (j.choose l)))).mul (hc.pow (s-j))
    exact z.mono (highCost de js lj (by omega) (by omega))

end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
    (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
    (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree≤4)
    (gw:wdeg (1048575+e) G≤ W+23897*e)
    (gt:totalDegree G≤13537):
    Truncation (F.coeff 1) (F.resultant G 1 2072) (1048575+e) (W+2072*H) e (β*2072):=by
  intro L l
  let B:=W+23897*e+2072*H+2072*t.u.natDegree-(L+1)*e
  have p:Part (F.coeff 1) (1048575+e) 2072 13537 B β L
      (C (t.u^2072)*(F.resultant G 1 2072)):=by
    rw [resultant_deg1_char2,Finset.mul_sum]
    apply sumPart
    intro j hj
    by_cases nz:G.coeff j=0
    · simp only [nz,zero_mul,mul_zero];exact emptyPart
    refine termPart t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
      (totalCap_coeff (totalDegree_le.mp gt) j nz) ?_
    intro i hi
    rw [mul_comm (1048575+e) i]
    exact (wdeg_le_iff _ _ _).mp gw j i _ (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
  obtain ⟨P,R,eq,pd,rc⟩:=p
  refine ⟨t.u^2072,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
  have b:(L+1)*e≤2072*e:=Nat.mul_le_mul_right _ l
  rw [natDegree_pow]
  unfold B
  omega

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres

/-- Conditions needed at each good label. -/
structure Roof (F:K[X][X][X]) (H e β:ℕ):Prop where
  slope:F.natDegree≤1
  hn:(F.coeff 1).coeff 0≠0
  hd:((F.coeff 1).coeff 0).natDegree=H
  hc:Cap (1048575+e) H (F.coeff 1)
  hy:(F.coeff 1).natDegree≤4
  fc: ∀j,(F.coeff 0).coeff j≠0 →
    ((F.coeff 0).coeff j).natDegree+(1048575+e)*j+1≤ H+(1048575+e)
  f0:((F.coeff 0).coeff 0).natDegree+1≤ H+1048575
  f1:(F.coeff 0).coeff 1=((F.coeff 1).coeff 0).derivative
  shift:Nonempty (Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)

omit [CharP K 2] in
theorem Roof.fw {F:K[X][X][X]} {H e β:ℕ} (p:Roof F H e β):
    wdeg (1048575+e) F≤ H+(1048575+e-1):=by
  apply (wdeg_le_iff _ _ _).mpr
  intro l j a n
  have nz:(F.coeff l).coeff j≠0:=by intro z;simp [z] at n
  have k:F.coeff l≠0:=by intro z;simp [z] at nz
  have h:=(le_natDegree_of_ne_zero k).trans p.slope
  have t:=le_natDegree_of_ne_zero n
  rw [mul_comm j]
  interval_cases l
  · have c:=p.fc j nz
    omega
  · have c:=p.hc j nz
    omega

omit [CharP K 2] in
theorem raising (G:K[X][X][X]) (W e:ℕ)
    (gw:wdeg 1048575 G≤ W+10360*e) (gt:totalDegree G≤13537):
    wdeg (1048575+e) G≤ W+23897*e:=by
  apply (wdeg_le_iff _ _ _).mpr
  intro l j a n
  have nz:(G.coeff l).coeff j≠0:=by intro z;simp [z] at n
  have k:G.coeff l≠0:=by intro z;simp [z] at nz
  have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
    (totalCap_coeff (totalDegree_le.mp gt) l k)
  have w:=(wdeg_le_iff _ _ _).mp gw l j a n
  have high:=Nat.mul_le_mul_right e d
  rw [add_mul] at high
  rw [show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
  have base:a+j*1048575+l*1048574≤ W+10360*e:=w
  clear * - base high
  rw [show (1048575-1:ℕ)=1048574 by decide]
  have h:=Nat.add_le_add base high
  rw [add_assoc W,←add_mul 10360] at h
  convert h using 1
  ac_rfl

private theorem clip_abstract (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
    (lo:1048575*21825≤ W+2072*H) (ep:0< e)
    (p:Roof F H e β)
    (old:Cap 1048575 (W+2072*H+10360*e) R)
    (qd:R.natDegree≤21825)
    (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
    (z:∀k:Fin 21826,∀j:Fin (height e (β*2072) k),(R.coeff k).coeff
      (index (W+2072*H) H k j)=0)
    (fresh:Cap (1048575+e) (W+2072*H+23897*e) R)
    (tc:Truncation (F.coeff 1) R (1048575+e) (W+2072*H) e (β*2072)):
    Cap 1048575 (W+2072*H) R:=by
  by_contra bad
  obtain ⟨k,a,c,n,_⟩:=bad_corner R _ _ _ ep bad
  have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
  have cap:=old k c.nz
  have alt:=fresh k c.nz
  rw [c.deg] at cap alt
  have even:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 flow0
  have top:=tilt_index _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
  obtain ⟨j,eq⟩:=index_mem e (β*2072) (W+2072*H) H k a (by omega) n even cap (fun _=>top)
  have zz:(R.coeff k).coeff (index (W+2072*H) H k j)=0:=z ⟨k,by omega⟩ j
  rw [eq,←c.deg,coeff_natDegree] at zz
  exact leadingCoeff_ne_zero.mpr c.nz zz

theorem label_clip (F G:K[X][X][X]) (W H e β:ℕ)
    (lo:1048575*21825≤ W+2072*H) (ep:0< e)
    (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 2072)
    (gw:wdeg 1048575 G≤ W+10360*e) (gt:totalDegree G≤13537)
    (old:Cap 1048575 (W+2072*H+10360*e) R)
    (qd:R.natDegree≤21825)
    (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
    (z:∀k:Fin 21826,∀j:Fin (height e (β*2072) k),(R.coeff k).coeff
      (index (W+2072*H) H k j)=0):
    Cap 1048575 (W+2072*H) R:=by
  have w:=raising G W e gw gt
  have fresh:Cap (1048575+e) (W+2072*H+23897*e) R:=by
    apply Cap.of_weight
    have d:=weightedSupportDegree_resultant_le F G (1048575+e) _ _ 1 2072 p.fw w (by omega)
    rw [one_mul,one_mul,Nat.add_sub_cancel] at d
    rw [eq]
    omega
  obtain ⟨t⟩:=p.shift
  refine clip_abstract F R W H e β lo ep p old qd flow0 z fresh ?_
  rw [eq]
  exact truncate F G W H e β t p.hc p.hy w gt

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres

/-- Extra restrictions on the same polynomial jointly constrained by Travel. -/
def many (F:ContactPoly (Polynomial K)) (H e β top:ℕ):Prop:=
  e=0 ∨ ∃S:Finset K,top< S.card ∧ ∀z∈S,Roof (evalZContact F z) H e β

def check (E H e β top:ℕ):Tri K →ₗ[K] (Rows e (β*2072) top→ K) where
  toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
  map_add' _ _:=by funext r;simp
  map_smul' _ _:=by funext r;simp only [AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]

section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
    (test:check E H e β top Q=0)
    (zz:∀k i,((Q.coeff k).coeff i).natDegree≤ top)
    (z:K) (k:Fin 21826) (j:Fin (height e (β*2072) k)):
    ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
  let i:=index E H k j
  have t:(Q.coeff k).coeff i=0:=by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro l
    rw [coeff_zero]
    by_cases h:l≤ top
    · exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
    exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
  rw [spec_coeff,coeff_map,t,map_zero]

theorem cap_global (Q:Tri K) (S:Finset K) (w E top:ℕ)
    (size:top< S.card) (zz:∀k i,((Q.coeff k).coeff i).natDegree≤ top)
    (c:∀z∈S,Cap w E (specialize Q z)):
    weightedSupportDegree Q w≤ E:=by
  unfold weightedSupportDegree
  apply Finset.sup_le
  intro k hk
  let j:=(Q.coeff k).natDegree
  by_contra! h
  have n:(Q.coeff k).coeff j≠0:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp hk)
  apply n
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective:Function.Injective (fun z:S=> (z:K)))
  · intro z
    by_contra! nz
    have e:((specialize Q z).coeff k).coeff j≠0:=by rw [spec_coeff,coeff_map,coe_evalRingHom];exact nz
    exact (not_le_of_gt h) ((c z z.property).at_coeff e)
  · rw [Fintype.card_coe]
    exact (zz _ _).trans_lt size

theorem spec_cap (Q:Tri K) (z:K) (w E:ℕ)
    (cap:weightedSupportDegree Q w≤ E):Cap w E (specialize Q z):=by
  intro k h
  rw [spec_coeff] at h ⊢
  have n:Q.coeff k≠0:=by intro he;rw [he,Polynomial.map_zero] at h;exact h rfl
  exact (Nat.add_le_add_right natDegree_map_le _).trans ((coeffWeight_le_of_ne Q w k n).trans cap)

omit [CharP K 2] in
theorem spec_total (G:ContactPoly (Polynomial K)) (z:K) (J:ℕ)
    (c:totalDegree G≤ J):totalDegree (evalZContact G z)≤ J:=by
  apply totalDegree_le.mpr
  intro k j h
  simp [evalZContact,coeff_map,(totalDegree_le.mp c) k j h]
end

theorem clipRaw (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
    (lo:1048575*21825≤ W+2072*H) (m:many F H e β top)
    (lf:F.natDegree≤1) (df:contactDeriv F=0)
    (gs:G.natDegree≤2072) (dg:contactDeriv G=0)
    (gw:wdeg 1048575 G≤ W+10360*e) (gt:totalDegree G≤13537)
    (Q:Tri K) (eq:Q=F.resultant G 1 2072)
    (qd:Q.natDegree≤21825)
    (zz:∀k i,((Q.coeff k).coeff i).natDegree≤ top)
    (old:weightedSupportDegree Q 1048575≤ W+2072*H+10360*e)
    (test:check (W+2072*H) H e β top Q=0):
    weightedSupportDegree Q 1048575≤ W+2072*H:=by
  by_cases zero:e=0
  · simpa only [zero,mul_zero,add_zero] using old
  obtain ⟨S,sz,g⟩:=m.resolve_left zero
  refine cap_global Q S _ _ _ sz zz ?_
  intro z hz
  have t:=row_zero Q _ _ _ _ _ test zz z
  have c:=spec_cap Q z _ _ old
  have b:(specialize Q z).natDegree≤21825:=natDegree_map_le.trans qd
  have f:=spec_flow F G 2072 lf gs df dg (by decide) z
  rw [←eq] at f
  exact label_clip (evalZContact F z) (evalZContact G z) W H e β lo (by omega) (g z hz)
    (specialize Q z) (by rw [eq,spec_res])
    (B6402WitnessRootLoad.specialize_degree _ _ _ gw z) (spec_total G z _ gt) c b f t

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres
def Ready (F:ContactPoly (Polynomial K)) (S:Finset K) (H e β:ℕ):Prop:=
  ∀z∈S,0< e→Roof (evalZContact F z) H e β

omit [CharP K 2] in
theorem Ready.many {F:ContactPoly (Polynomial K)} {S:Finset K} {H e β top:ℕ}
    (r:Ready F S H e β) (sz:top< S.card):many F H e β top:=by
  by_cases z:e=0
  · exact .inl z
  exact .inr ⟨S,sz,fun i hi=>r i hi (by omega)⟩

omit [CharP K 2] in
theorem cap_eval (Q:K[X][X]) (P:K[X]) (w E:ℕ)
    (pc:P.natDegree≤ w) (c:Cap w E Q):(Q.eval P).natDegree≤ E:=by
  apply B6407Prefix.eval_degree_le_of_cap _ _ _ _ pc
  intro i hi
  rw [mul_comm i];exact c i hi

omit [CharP K 2] in
theorem eval_lead (h:K[X][X]) (P:K[X]) (w H e:ℕ) (pc:P.natDegree≤ w) (ep:0< e)
    (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (c:Cap (w+e) H h):
    h.eval P≠0∧(h.eval P).natDegree=H:=by
  have peak:(h.eval P).coeff H≠0:=by
    have ev:h.eval P=∑ j∈Finset.range (h.natDegree+1),h.coeff j*P^j:=by
      unfold Polynomial.eval
      simpa only [RingHom.id_apply] using h.eval₂_eq_sum_range' (RingHom.id K[X]) (Nat.lt_succ_self h.natDegree) P
    rw [ev,finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [pow_zero,mul_one,←hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
    · intro j _ jn
      by_cases z:h.coeff j=0
      · simp [z]
      have b:=c j z
      have g:0< e*j:=Nat.mul_pos ep (by omega)
      rw [add_mul,mul_comm w j] at b
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        ((Nat.add_le_add_left (natDegree_pow_le_of_le j pc) _).trans_lt (by omega)))
  exact ⟨fun z=>peak (by rw [z,coeff_zero]),le_antisymm
    (cap_eval h P _ _ (pc.trans (Nat.le_add_right w e)) c) (le_natDegree_of_ne_zero peak)⟩

theorem clipLoad (F G:ContactPoly (Polynomial K)) (S:Finset K) (W H e β:ℕ)
    (r:Ready F S H e β)
    (gs:G.natDegree≤2072) (gw:wdeg 1048575 G≤ W+10360*e)
    (wc:weightedSupportDegree (F.resultant G 1 2072) 1048575≤ W+2072*H)
    (z:K) (hz:z∈S) (P:K[X]) (pd:P.natDegree≤1048575)
    (onF:evalContact (evalZContact F z) P=0):
    (evalContact (evalZContact G z) P).natDegree≤ W:=by
  by_cases zero:e=0
  · rw [zero,mul_zero,add_zero] at gw
    exact natDegree_evalContact_le _ _ (by decide) _ _ pd
      (B6402WitnessRootLoad.specialize_degree _ _ _ gw z)
  have ep:0< e:=by omega
  have p:=r z hz ep
  have c:=spec_cap _ z _ _ wc
  rw [spec_res] at c
  have d:=cap_eval _ _ _ _ pd c
  obtain ⟨hn,hd⟩:=eval_lead _ _ _ _ _ pd ep p.hn p.hd p.hc
  by_cases n:evalContact (evalZContact G z) P=0
  · rw [n,natDegree_zero];exact Nat.zero_le _
  rw [resultant_on_witness (evalZContact F z) (evalZContact G z) P 2072 p.slope (natDegree_map_le.trans gs) onF,
    natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
  omega

end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
    {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}

open B6402QuotientSpace
namespace FixedData
variable (p:FixedData F x y k U S P t H)
set_option maxHeartbeats 4200000 in
theorem sweep51 [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K→ℕ) (h:ℕ)
    (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
    (hw:1< w) (lf:F.natDegree≤1) (df:contactDeriv F=0)
    (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
    (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
    (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
    (size:T+s*H+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0)
    (ww:w=1048575) (ss:s=2072) (jj:J=13537)
    (lo:w*(J+4*s)≤ W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
    ∃A:Global K w (W+10360*e) s q T →ₗ[K] (Rows e (β*2072) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b→ K),
      ∀u:Global K w (W+10360*e) s q T,totalDegree (source q T u)≤ J →
      F.resultant (source q T u) 1 s≠0→(F.resultant (source q T u) 1 s).natDegree≤ J+4*s →
      (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h) →
      A u=0→FixedPrize F (source q T u) x y k U S P t s d b∧Moved x S P t bonus F (source q T u) ∧
        weightedSupportDegree (F.resultant (source q T u) 1 s) w≤ W+s*(WF-(w-1)):=by
  obtain ⟨av,lv⟩:=mov
  obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
  let c:Tri K →ₗ[K] (Rows e (β*2072) (T+s*H)→ K):=
    check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
  refine ⟨(stack c (stack av at₁)).comp (raw F w (W+10360*e) s q T),?_⟩
  intro u td qn qd ord tests
  let G:=source q T u
  let Q:=F.resultant G 1 s
  obtain ⟨tc,tx⟩:=stack_zero c (stack av at₁) Q tests
  obtain ⟨tv,tt⟩:=stack_zero av at₁ Q tx
  obtain ⟨dg,gs,gw,gz⟩:=source_bounds (show 0< w by omega) u
  have wt:=B6402RegularSystem.resultant_weight F G q H T s hf gz
  have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree≤ T+s*H:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    by_contra hn
    have hh:=wt j i l hn
    simp only [zero_mul,zero_add,one_mul] at hh
    omega
  have h:weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=by
    have old:weightedSupportDegree Q w≤ W+s*(WF-(w-1))+10360*e:=by
      rw [add_right_comm]
      simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF (W+10360*e) 1 s fweight gw (by simpa using hwf)
    have m:=r.many (top:=T+s*H) (by omega)
    subst w s J
    exact clipRaw F G W (WF-(1048575-1)) e β (T+2072*H) lo m lf df gs dg gw td Q rfl qd zz old tc
  refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
  intro j
  by_cases hj:Q.coeff j=0
  · simp [hj]
  exact Nat.le_sub_of_add_le ((coeffWeight_le_of_ne Q w j hj).trans h)
end FixedData

end
end ProximityPrize.SubmissionBinaryLower.Pole48
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48

open Infinity51
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407MixedGradedShear P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]

theorem cleared51 {w W WF s q T H J d d1 e β:ℕ} {bonus:K→ℕ}
    (hw:1< w) (hs:1≤ s)
    (x:I↪K) (y:I→ K[X]) (reg:R→ I)
    (regularSites:Finset I) (depth:ℕ)
    (k m b:I→ℕ) (br:R→ℕ)
    (cover: ∀ i∈regularSites, ∃ r,reg r=i∧br r=depth)
    (mark: ∀ i,b i≠0 →
      ∃ r:R,reg r=i∧br r=b i)
    (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
    (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
    (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
    (_fweight:wdeg w F≤ WF) (_hwf:w-1≤ WF)
    (quartic:(F.coeff 1).natDegree=4)
    (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg: ∀ r,k (reg r)=2)
    (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u:Global K w (W+10360*e) s q T) (v:Aux K m k s 1 q T H)
    (proper:resultant F (source q T u) 1 s≠0)
    (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)

    (U:Finset I) (S:Finset K) (P₀:K→ K[X]) (t:K[X])
    (p:FixedData F x y k U S P₀ t H)
    (ww:w=1048575) (ss:s=2072) (r:Ready F S (WF-(w-1)) e β)
    (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) →
       FixedPrize F (source q T u) x y k U S P₀ t s d d1∧Moved x S P₀ t bonus F (source q T u) ∧
       weightedSupportDegree (F.resultant (source q T u) 1 s) w≤ W+s*(WF-(w-1))):
    ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
      (∀ i,(k i=0→Tangent47.fibre F (x i) (y i) 1≠0)→bill (k i) (m i) s d d1 (i∈U)≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,z∈S → ∀ (fits:Finset I),(P₀ z).natDegree≤ w→evalContact (evalZContact F z) (P₀ z)=0 →
        (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z) →
        (∀i,k i=0→i∈fits→(Tangent47.fibre F (x i) (y i) 1).eval z≠0) →
        W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
        BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
  classical
  let G:=source q T u
  let Q:=resultant F G 1 s
  have hw0:0< w:=by omega
  obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
  have Ftop:F.coeff 1≠0:=by rw [←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
    simpa only [G,source,resultantOrder] using p
  obtain ⟨fp,mv,wc⟩:=law ordR
  have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
    simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
      show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
  have loc (i:I) (hi:i∈regularSites):
      C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
    obtain ⟨r,hr,hb⟩:=cover i hi
    rw [←hr,←hb]
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))):=by
    have h:=ord (reg r)
    rw [kreg r] at h
    simpa only [B6402RegularWitness.top F _ _ quartic.le] using
      B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
  obtain ⟨excluded,count,safe⟩:=B6402RegularExceptions.excluded F q H height
    (fun r:R=> x (reg r)) Finset.univ
    (fun r _=> B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
  have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h:=B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
    omega

  have loss:excluded.card≤ Fintype.card R*H:=by simpa only [Finset.card_univ] using count
  obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
  have ln:=loc_ne x regularSites depth
  have qp:Q'.natDegree≤ J+4*s:=by
    change Q.natDegree≤ J+4*s at qcap
    rw [eq,natDegree_mul ln qn] at qcap
    omega
  have weight:weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)):=by
    have h:weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=wc
    rw [eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
    exact h
  refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩

  · intro i fhn
    have hr:=residual_line x regularSites depth i (y i) Q Q' qn eq
    have ho:bill (k i) (m i) s d d1 (i∈U)≤ lineOrd Q (x i) (y i):=by
      apply (ordGE_iff proper _ _ _).mp

      exact p.line s d d1 G fp i (m i) fhn (ordR i)
    omega
  · intro z hz zS fits pd onF agree unitfit load
    let P:=P₀ z
    let n (i:I):=if i∈fits then 2*m i else 2*b i
    have div (i:I):(X-C (x i))^(n i)∣evalContact (evalZContact G z) P:=by
      by_cases h:i∈fits
      · rw [show n i=2*m i by simp only [n,ite_eq_left h]]
        exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
          (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) ((agree i).mp h)
      simp only [n,ite_eq_right h]
      by_cases b0:b i=0
      · simp [b0]
      obtain ⟨r,hr,dR⟩:=mark i b0
      have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=> h ((agree i).mpr eq)
      have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
      rw [←hr,←dep]
      exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
        slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
    have dG:(evalContact (evalZContact G z) P).natDegree≤ W:=by
      subst w s
      exact clipLoad F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF

    have miss (i:I) (hk:k i=0):b i=0:=by
      by_contra hb
      obtain ⟨r,hr,_⟩:=mark i hb
      have h:=kreg r
      rw [hr,hk] at h
      contradiction
    have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
    have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
      triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
    rw [eq,P64Cofactor.triEval_mul] at root
    exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)

end ProximityPrize.SubmissionBinaryLower.Pole48
end
