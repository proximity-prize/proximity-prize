import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.DC.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
section
def height (e extra k:ℕ):ℕ:=
 if k<=13537 then 5500*e else ((111685+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 22338,Fin (height e extra k))×Fin (top+1)
private def wC (e extra k:ℤ):=(2*(111689+extra)-5*(k-1))*k*e
lemma bF3 (e extra:ℕ):
  2*(∑k∈Finset.range 22338,height e extra k)<=(197321300+2200*extra)*e:=by
 have p: ∑k∈Finset.range 13538,height e extra k=13538*(5500*e):=by
  calc
   _= ∑ _k∈Finset.range 13538,5500*e:=by
     refine Finset.sum_congr rfl fun k b=>?_
     rw[Finset.mem_range] at b
     simp[height,show k<=13537 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 13538 22338,(height e extra k:ℤ)) <=
   wC e extra (22338:ℕ)-wC e extra (13538:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>wC e extra k) (show 13538<=22338 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k b=>?_
  rw[Finset.mem_Ico] at b
  have d:8*(height e extra k)<=(111685+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right oQ]
   by_cases c:e=0
   ·simp[c]
   omega
  have a:5*k<=111685+extra:=by omega
  zify [a] at d
  unfold wC
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 13538<=22338 by decide),p]
 zify
 unfold wC at t
 push_cast at t
 linarith only[t]
lemma byJ (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((197321300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (bF3 e extra)
lemma bGc (e extra E H k a:ℕ)
  (d:1048575*k<=E)
  (f:E< a+1048575*k)
  (c:(a+H*k)%2=0)
  (cap:a+1048575*k<=E+11000*e)
  (b:13537< k->4*(a+1048575*k)<=4*E+(111685+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize b oQ
  omega
 ·unfold index
  simp only
  omega
end
section
open ul7
structure cd1 (Q:K[X][X]) (w D k a:ℕ):Prop where
 nz:Q.coeff k≠0
 deg:(Q.coeff k).natDegree=a
 left: ∀j,j< k->Q.coeff j≠0->(Q.coeff j).natDegree+D*j< a+D*k
 right: ∀j,k< j->Q.coeff j≠0->(Q.coeff j).natDegree+w*j< a+w*k
omit [CharP K 2] in
lemma fwz (P R:K[X]) (m n:ℕ) (c:P.natDegree<=m) (d:R.natDegree<=n):
  (P*R).coeff (m+n)=P.coeff m*R.coeff n:=by
 rw[coeff_mul,Finset.sum_eq_single_of_mem (m,n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
 ·intro x a b
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at a
  by_cases h:m< x.1
  ·rw[coeff_eq_zero_of_natDegree_lt (c.trans_lt h),zero_mul]
  rw[coeff_eq_zero_of_natDegree_lt (d.trans_lt (show n< x.2 by
   by_contra! e
   exact b (Prod.ext oQ oQ))),mul_zero]
omit [CharP K 2] in
lemma bRX (R:K[X]) (j:ℕ):(X*R.derivative).coeff j=R.coeff j*j:=by
 cases j with
 | zero=>simp
 | succ j=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
omit [CharP K 2] in
lemma euler_cap (R:K[X]):(X*R.derivative).natDegree<=R.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j a
 rw[bRX,coeff_eq_zero_of_natDegree_lt a,zero_mul]
lemma agX (f h Q:K[X][X]) (w D H k a:ℕ)
  (d:cd1 Q w D k a)
  (C:h.coeff 0≠0) (m:(h.coeff 0).natDegree=H)
  (B:∀j,h.coeff j≠0->(h.coeff j).natDegree+D*j<=H)
  (v:∀j,f.coeff j≠0->(f.coeff j).natDegree+D*j+1<=H+D)
  (E:(f.coeff 0).natDegree+1<=H+w)
  (u:f.coeff 1=(h.coeff 0).derivative)
  (t:als f h Q=0):
  (a+H*k)%2=0:=by
 have x:(X*((h*KN Q).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*a:=by
  rw[coeff_mul h (KN Q),Finset.mul_sum,finsetSum_coeff,
   Finset.sum_eq_single_of_mem (0,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))]
  ·simp only[coeff_dXBi]
   rw[mul_left_comm,fwz _ _ _ _ m.le ((euler_cap _).trans d.deg.le),
    bRX,<-m,<-d.deg,coeff_natDegree,coeff_natDegree,mul_assoc]
  ·intro i g s
   rw[Finset.HasAntidiagonal.mem_antidiagonal] at g
   rw[coeff_dXBi,mul_left_comm]
   by_cases p:h.coeff i.1=0
   ·simp[p]
   by_cases r:Q.coeff i.2=0
   ·simp[r]
   have n:i.2< k:=by
    by_contra! A
    exact s (Prod.ext oQ oQ)
   have c:=B i.1 p
   have l:=d.left i.2 n r
   apply coeff_eq_zero_of_natDegree_lt
   refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_left (euler_cap _) _) ?_)
   rw[<-g,mul_add] at l
   omega
 have y:(X*((f*Q.derivative).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*H*k:=by
  cases k with
  | zero=>
   simp only[mul_coeff_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one,mul_zero]
   by_cases r:Q.coeff 1=0
   ·simp[r]
   apply coeff_eq_zero_of_natDegree_lt
   have l:=d.right 1 (by decide) r
   simp only[mul_zero,mul_one,add_zero] at l
   refine natDegree_mul_le.trans_lt ?_
   rw[natDegree_X]
   have b:=natDegree_mul_le (p:=f.coeff 0) (q:=Q.coeff 1)
   omega
  | succ k=>
   rw[coeff_mul f Q.derivative,Finset.mul_sum,finsetSum_coeff,
    Finset.sum_eq_single_of_mem (1,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
   ·simp only[u,coeff_derivative,<-Nat.cast_succ]
    rw[<-mul_assoc,<-mul_assoc,coeff_mul_natCast,
     fwz _ _ _ _ ((euler_cap _).trans m.le) d.deg.le,
     bRX,<-m,<-d.deg,coeff_natDegree,coeff_natDegree]
    ring
   ·intro i g s
    rw[Finset.HasAntidiagonal.mem_antidiagonal] at g
    rw[coeff_derivative,<-Nat.cast_succ,<-mul_assoc,<-mul_assoc,coeff_mul_natCast]
    by_cases p:f.coeff i.1=0
    ·simp[p]
    by_cases r:Q.coeff (i.2+1)=0
    ·simp[r]
    suffices ((X*f.coeff i.1)*Q.coeff (i.2+1)).natDegree< H+a by
     rw[coeff_eq_zero_of_natDegree_lt this,zero_mul]
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_)
    rw[natDegree_X]
    by_cases z:i.1=0
    ·rw[z]
     have l:=d.right (i.2+1) oQ r
     rw[show i.2=k+1 by omega,mul_add w _ 1,mul_one] at l
     rw[show i.2=k+1 by omega]
     omega
    have n:i.2+1< k+1:=by
     by_contra! A
     exact s (Prod.ext oQ oQ)
    have c:=v i.1 p
    have l:=d.left _ n r
    rw[mul_add D i.2 1,mul_one,<-g,mul_add] at l
    omega
 have e:=congrArg (fun F:K[X][X]=>(X*F.coeff k).coeff (H+a)) t
 simp only[als,coeff_add,mul_add,x,y,coeff_zero,mul_zero] at e
 have o:(h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*((a+H*k:ℕ):K)=0:=by
  push_cast
  rw[mul_add,<-mul_assoc]
  exact e
 exact Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K 2 _).mp
  ((mul_eq_zero.mp o).resolve_left (mul_ne_zero (leadingCoeff_ne_zero.mpr C)
   (leadingCoeff_ne_zero.mpr d.nz))))
end
section
omit [CharP K 2] in
lemma front (Q:K[X][X]) (D:ℕ) (_nz:Q≠0) (a:ℕ->Prop)
  (some:∃j,Q.coeff j≠0/\a j):
  ∃ k,Q.coeff k≠0/\a k /\
   (∀ j,Q.coeff j≠0->a j->(Q.coeff j).natDegree+D*j<=(Q.coeff k).natDegree+D*k) /\
   (∀ j,j< k->Q.coeff j≠0->a j->(Q.coeff j).natDegree+D*j<(Q.coeff k).natDegree+D*k):=by
 let S:=Q.support.filter a
 let f (j:ℕ):=(Q.coeff j).natDegree+D*j
 have o:S.Nonempty:=by
  obtain⟨j,h,g⟩:=some
  exact⟨j,Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,g⟩⟩
 obtain⟨j,hj,mj⟩:=Finset.exists_max_image S f o
 have c:∃l,l∈S/\f l=f j:=⟨j,hj,rfl⟩
 let k:=Nat.find c
 have b:=Nat.find_spec c
 change k∈S/\f k=f j at b
 obtain⟨ks,kg⟩:=Finset.mem_filter.mp b.1
 refine⟨k,mem_support_iff.mp ks,kg,?_,?_⟩
 ·intro l n g
  exact(mj l (Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩)).trans b.2.ge
 ·intro l m n g
  have e:l∈S:=Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩
  exact lt_of_le_of_ne ((mj l e).trans b.2.ge) (fun d=>Nat.find_min c m ⟨e,d.trans b.2⟩)
def Cap (D B:ℕ) (Q:K[X][X]):Prop:=
 ∀ j,Q.coeff j≠0->(Q.coeff j).natDegree+D*j<=B
namespace Cap
omit [CharP K 2]
variable {D B E a:ℕ} {P Q:K[X][X]}
lemma weight (c:Cap D B Q):tG Q D<=B:=by
 unfold tG
 apply Finset.sup_le
 intro i a
 exact c i (mem_support_iff.mp a)
lemma cQK (h:tG Q D<=B):Cap D B Q:=
 fun i a=>(ukg Q D i a).trans h
lemma cuA (c:Cap D B Q) {i j:ℕ} (h:(Q.coeff i).coeff j≠0):j+D*i<=B:=by
 have b:Q.coeff i≠0:=by intro a;simp[a] at h
 exact(Nat.add_le_add_right (le_natDegree_of_ne_zero h) _).trans (c i b)
lemma iNI (c:∀i j,(Q.coeff i).coeff j≠0->j+D*i<=B):Cap D B Q:=by
 intro i a
 exact c i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr a)
lemma mono (c:Cap D B Q) (h:B<=E):Cap D E Q:=fun i a=>(c i a).trans h
lemma zero:Cap D B (0:K[X][X]):=by simp[Cap]
lemma const (p:K[X]) (h:p.natDegree<=B):Cap D B (C p):=by
 intro i a
 by_cases z:i=0
 ·simpa only[z,coeff_C_zero,mul_zero,add_zero] using h
 ·exact(a (by simp[coeff_C,z])).elim
lemma one:Cap D 0 (1:K[X][X]):=by
 simpa only[C_1] using (const (D:=D) (1:K[X]) (show (1:K[X]).natDegree<=0 by simp))
lemma mul (p:Cap D B P) (q:Cap D E Q):Cap D (B+E) (P*Q):=by
 by_cases h:P=0
 ·rw[h,zero_mul];exact zero
 by_cases g:Q=0
 ·rw[g,mul_zero];exact zero
 exact cQK ((fwR _ _ _ h g).trans (Nat.add_le_add p.weight q.weight))
lemma pow (p:Cap D B P) (m:ℕ):Cap D (m*B) (P^m):=by
 induction m with
 | zero=>rw[pow_zero,zero_mul];exact one
 | succ m ih=>rw[pow_succ,Nat.succ_mul];exact ih.mul p
lemma add (p:Cap D B P) (q:Cap D B Q):Cap D B (P+Q):=by
 apply iNI
 intro i j h
 by_contra! b
 have z:(P.coeff i).coeff j=0:=by by_contra a;exact(not_le_of_gt b) (p.cuA a)
 have w:(Q.coeff i).coeff j=0:=by by_contra a;exact(not_le_of_gt b) (q.cuA a)
 simp[z,w] at h
end Cap
omit [CharP K 2] in
lemma dxA (Q:K[X][X]) (w e E:ℕ) (g:0< e) (b:¬Cap w E Q):
  ∃ k a,cd1 Q w (w+e) k a/\E< a+w*k /\
   (∀ j,Q.coeff j≠0->E<(Q.coeff j).natDegree+w*j ->
    (Q.coeff j).natDegree+(w+e)*j<=a+(w+e)*k):=by
 have n:Q≠0:=by intro z;rw[z] at b;exact b Cap.zero
 unfold Cap at b
 push Not at b
 obtain⟨k,kn,kg,m,l⟩:=front Q (w+e) n (fun j=>E<(Q.coeff j).natDegree+w*j) b
 refine⟨k,_,⟨kn,rfl,?_,?_⟩,kg,m⟩
 ·intro j h q
  by_cases c:E<(Q.coeff j).natDegree+w*j
  ·exact l j h q c
  have f:=Nat.mul_le_mul_left e h.le
  rw[add_mul,add_mul]
  omega
 ·intro j h q
  by_cases c:E<(Q.coeff j).natDegree+w*j
  ·have f:=Nat.mul_lt_mul_of_pos_left h g
   have d:=m j q c
   rw[add_mul,add_mul] at d
   omega
  omega
end
section
omit [CharP K 2]
lemma lPm (h P:K[X][X]) (H D j:ℕ)
  (e:h.coeff 0≠0) (a:(h.coeff 0).natDegree=H) (d:Cap D H h)
  (k:P.coeff j≠0) (l:∀i,i< j->P.coeff i≠0 ->
    (P.coeff i).natDegree+D*i<(P.coeff j).natDegree+D*j):
  ((h*P).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
 rw[coeff_mul h P,finsetSum_coeff,Finset.sum_eq_single_of_mem (0,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))]
 ·rw[fwz _ _ _ _ a.le le_rfl,<-a,coeff_natDegree,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr e) (leadingCoeff_ne_zero.mpr k)
 ·intro i b g
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at b
  by_cases p:h.coeff i.1=0
  ·simp[p]
  by_cases r:P.coeff i.2=0
  ·simp[r]
  have f:i.2< j:=by
   by_contra! m
   exact g (Prod.ext oQ oQ)
  have c:=d i.1 p
  have q:=l i.2 f r
  rw[show D*j=D*i.1+D*i.2 by rw[<-mul_add,b]] at q
  exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt oQ)
lemma eje (h P Q R:K[X][X]) (u:K[X]) (w D H B k a:ℕ)
  (d:cd1 Q w D k a)
  (y:h.coeff 0≠0) (x:(h.coeff 0).natDegree=H) (o:Cap D H h)
  (I:u≠0) (g:C u*Q=h*P+R)
  (s:Cap D B R) (E:B< u.natDegree+a+D*k):k<=P.natDegree:=by
 have n:((C u*Q).coeff k).coeff (u.natDegree+a)≠0:=by
  rw[coeff_C_mul,<-d.deg,coeff_mul_degree_add_degree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr I) (leadingCoeff_ne_zero.mpr d.nz)
 have f:((h*P).coeff k).coeff (u.natDegree+a)≠0:=by
  have r:(R.coeff k).coeff (u.natDegree+a)=0:=by by_contra! nz;exact(not_le_of_gt E) (s.cuA nz)
  rw[g,coeff_add,coeff_add,r,add_zero] at n
  exact n
 have p:P≠0:=by intro z;simp[z] at f
 have some: ∃i,P.coeff i≠0/\True:=⟨P.natDegree,by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr p,trivial⟩
 obtain⟨j,pj,_,m,l⟩:=front P D p (fun _=>True) some
 have c:Cap D ((P.coeff j).natDegree+D*j) P:=fun i h=>m i h trivial
 have b:=(o.mul c).cuA f
 have G:(R.coeff j).coeff (H+(P.coeff j).natDegree)=0:=by
  by_contra! nz
  have v:=s.cuA nz
  omega
 have t:=lPm h P H D j y x o pj (fun i r n=>l i r n trivial)
 have z:((C u*Q).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
  rw[g,coeff_add,coeff_add,G,add_zero]
  exact t
 rw[coeff_C_mul] at z
 have q:Q.coeff j≠0:=by intro r;simp[r] at z
 have e:=(le_natDegree_of_ne_zero z).trans natDegree_mul_le
 by_contra! A
 have r:=d.left j ((le_natDegree_of_ne_zero pj).trans_lt A) q
 omega
def a1Y (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<2200 -> ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0 /\
  C u*Q=h^(2200-L)*P+R/\P.natDegree<=13537+extra+4*L /\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+24537*e
lemma bF7 (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (g:0< e) (c:cd1 Q w (w+e) k a)
  (p:h.coeff 0≠0) (o:(h.coeff 0).natDegree=H) (n:Cap (w+e) H h)
  (v:a1Y h Q (w+e) E e extra)
  (q:k<=22337) (cap:a+(w+e)*k<=E+24537*e):
  4*(a+w*k)<=4*E+(111685+extra-5*k)*e:=by
 let σ:=E+24537*e-(a+(w+e)*k)
 have j:k*e<=22337*e:=Nat.mul_le_mul_right _ q
 have A:σ+(a+w*k)+k*e=E+24537*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have t:k*e<=(13537+extra)*e+4*σ:=by
  by_cases m:2200*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have s:L<2200:=(Nat.div_lt_iff_lt_mul g).mpr oQ
  have y:L*e<=σ:=Nat.div_mul_le_self _ _
  have x:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
  obtain⟨u,P,R,B,un,ea,pc,rc,rb⟩:=v L s
  have l:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have f:(h^(2200-L)).coeff 0≠0:=by
   rw[l]
   exact pow_ne_zero _ p
  have d:((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[l,natDegree_pow,o]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have r:=eje _ _ Q _ u _ _ _ B _ _ c f d (n.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (r.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 111685,add_mul 13537] at *
 omega
end
section
structure auR (f h:K[X][X]) (D H e β:ℕ) where
 u:K[X]
 A:K[X][X]
 δ:K[X][X]
 un:u≠0
 eq:C u*f=δ+A*h
 ac:Cap D (u.natDegree+(D-1)) A
 dc:Cap D (u.natDegree+H+(D-1-e)) δ
 ad:A.natDegree<=1+β
 dd:δ.natDegree<=5+β
private def wB (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<=J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private lemma wD {h:K[X][X]} {D s J B β L:ℕ}:wB h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private lemma wE {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I->K[X][X]}
  (p:∀i∈S,wB h D s J B β L (f i)):wB h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact wD
 | @insert i S hn ih=>
  obtain⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain⟨P',R',eq',pd',rc'⟩:=ih (fun l a=>p l (Finset.mem_insert_of_mem a))
  refine⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private lemma wI (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast]
 apply Cap.const
 rw[<- C_eq_natCast,natDegree_C]
private lemma wJ (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<- C_eq_natCast,natDegree_C]
private lemma wF {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (a:g.natDegree+j<=J) (e:δ.natDegree<=5+β) (d:A.natDegree<=1+β)
  (f:h.natDegree<=4) (k:j<=s) (m:l<=j) (o:l<=L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<=J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ d))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ e))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[wJ,add_zero]
 refine(Nat.add_le_add b (natDegree_pow_le_of_le _ f)).trans ?_
 have βb:=Nat.mul_le_mul_right β k
 zify [m,o] at a βb ⊢
 linarith only[a,βb]
private lemma wG {W D B H U e s j l L:ℕ}
  (c:e<=D-1) (d:j<=s) (f:l<=j) (g:L< l) (a:B+j*(D-1)<=W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e g
 zify [d,f,c] at b a ⊢
 linarith only[b,a]
private lemma wH {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:auR f h D H e β)
  (m:Cap D H h) (v:h.natDegree<=4) (p:e<=D-1) (b:j<=s) (B:L<=s)
  (r:g.natDegree+j<=J) (d:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<=W):
  wB h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have a:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel b]]
  ring
 rw[a,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply wE
 intro l x
 have n:l<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp x)
 by_cases y:l<=L
 ·refine⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    wF r t.dd t.ad v b n y,Cap.zero⟩
  have o:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[o];ring
 ·by_cases k:g=0
  ·simp only[k,mul_zero,zero_mul];exact wD
  have E:j*(D-1)<=W:=by
   have c:=d g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr k)
   omega
  have q:Cap D (W-j*(D-1)) g:=fun i w=>Nat.le_sub_of_add_le (d i w)
  refine⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul q).mul
   (((t.dc.pow l).mul ((t.ac.mul m).pow (j-l))).mul (wI D (j.choose l)))).mul (m.pow (s-j))
  exact z.mono (wG p b n oQ oQ)
end
lemma truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:auR (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (f:Cap (1048575+e) H (F.coeff 1)) (g:(F.coeff 1).natDegree<=4)
  (d:wdeg (1048575+e) G<=W+24537*e)
  (c:totalDegree G<=13537):
  a1Y (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l
 let B:=W+24537*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:wB (F.coeff 1) (1048575+e) 2200 13537 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
  rw[unr,Finset.mul_sum]
  apply wE
  intro j k
  by_cases a:G.coeff j=0
  ·simp only[a,zero_mul,mul_zero];exact wD
  refine wH t f g oQ (Nat.le_of_lt_succ (Finset.mem_range.mp k)) l.le
   (u5n (upw.mp c) j a) ?_
  intro i h
  rw[mul_comm (1048575+e) i]
  exact(ug4 _ _ _).mp d j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h)
 obtain⟨P,R,eq,pd,rc⟩:=p
 refine⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=2200*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
structure bo3 (F:K[X][X][X]) (H e β:ℕ):Prop where
 slope:F.natDegree<=1
 hn:(F.coeff 1).coeff 0≠0
 hd:((F.coeff 1).coeff 0).natDegree=H
 hc:Cap (1048575+e) H (F.coeff 1)
 hy:(F.coeff 1).natDegree<=4
 fc: ∀j,(F.coeff 0).coeff j≠0 ->
  ((F.coeff 0).coeff j).natDegree+(1048575+e)*j+1<=H+(1048575+e)
 f0:((F.coeff 0).coeff 0).natDegree+1<=H+1048575
 f1:(F.coeff 0).coeff 1=((F.coeff 1).coeff 0).derivative
 shift:Nonempty (auR (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
omit [CharP K 2] in
lemma bo3.fw {F:K[X][X][X]} {H e β:ℕ} (p:bo3 F H e β):
  wdeg (1048575+e) F<=H+(1048575+e-1):=by
 apply(ug4 _ _ _).mpr
 intro l j a n
 have b:(F.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:F.coeff l≠0:=by intro z;simp[z] at b
 have h:=(le_natDegree_of_ne_zero k).trans p.slope
 have t:=le_natDegree_of_ne_zero n
 rw[mul_comm j]
 interval_cases l
 ·have c:=p.fc j b
  omega
 ·have c:=p.hc j b
  omega
omit [CharP K 2] in
lemma bHj (G:K[X][X][X]) (W e:ℕ)
  (m:wdeg 1048575 G<=W+11000*e) (g:totalDegree G<=13537):
  wdeg (1048575+e) G<=W+24537*e:=by
 apply(ug4 _ _ _).mpr
 intro l j a n
 have f:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at f
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero f) _).trans
  (u5n (upw.mp g) l k)
 have w:=(ug4 _ _ _).mp m l j a n
 have b:=Nat.mul_le_mul_right e d
 rw[add_mul] at b
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have c:a+j*1048575+l*1048574<=W+11000*e:=w
 clear*-c b
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add c b
 rw[add_assoc W,<-add_mul 11000] at h
 convert h using 1
 ac_rfl
private lemma wK (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (v:1048575*22337<=W+2200*H) (q:0< e)
  (p:bo3 F H e β)
  (m:Cap 1048575 (W+2200*H+11000*e) R)
  (t:R.natDegree<=22337)
  (b:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)
  (d:Cap (1048575+e) (W+2200*H+24537*e) R)
  (u:a1Y (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra l
 obtain⟨k,a,c,n,_⟩:=dxA R _ _ _ q l
 have s:=(le_natDegree_of_ne_zero c.nz).trans t
 have g:=m k c.nz
 have f:=d k c.nz
 rw[c.deg] at g f
 have h:=agX _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 b
 have o:=bF7 _ R _ _ _ _ _ _ _ q c p.hn p.hd p.hc u s f
 obtain⟨j,eq⟩:=bGc e (β*2200) (W+2200*H) H k a oQ n h g (fun _=>o)
 have r:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at r
 exact leadingCoeff_ne_zero.mpr c.nz r
lemma bF4 (F G:K[X][X][X]) (W H e β:ℕ)
  (m:1048575*22337<=W+2200*H) (h:0< e)
  (p:bo3 F H e β) (R:K[X][X]) (f:R=F.resultant G 1 2200)
  (l:wdeg 1048575 G<=W+11000*e) (g:totalDegree G<=13537)
  (c:Cap 1048575 (W+2200*H+11000*e) R)
  (n:R.natDegree<=22337)
  (a:als (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=bHj G W e l g
 have b:Cap (1048575+e) (W+2200*H+24537*e) R:=by
  apply Cap.cQK
  have d:=uu4 F G (1048575+e) _ _ 1 2200 p.fw w oQ
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[f]
  omega
 obtain⟨t⟩:=p.shift
 refine wK F R W H e β m h p c n a z b ?_
 rw[f]
 exact truncate F G W H e β t p.hc p.hy w g
end
section
def many (F:ContactPoly (Polynomial K)) (H e β top:ℕ):Prop:=
 e=0\/∃S:Finset K,top< S.card/\∀z∈S,bo3 (ubu F z) H e β
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*2200) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
lemma row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (z:K) (k:Fin 22338) (j:Fin (height e (β*2200) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<=top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt oQ)
 rw[a5m,coeff_map,t,map_zero]
lemma dxD (Q:Tri K) (S:Finset K) (w E top:ℕ)
  (a:top< S.card) (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (c:∀z∈S,Cap w E (specialize Q z)):
  tG Q w<=E:=by
 unfold tG
 apply Finset.sup_le
 intro k b
 let j:=(Q.coeff k).natDegree
 by_contra! h
 have n:(Q.coeff k).coeff j≠0:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp b)
 apply n
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective:Function.Injective (fun z:S=>(z:K)))
 ·intro z
  by_contra! d
  have e:((specialize Q z).coeff k).coeff j≠0:=by rw[a5m,coeff_map,coe_evalRingHom];exact d
  exact(not_le_of_gt h) ((c z z.property).cuA e)
 ·rw[Fintype.card_coe]
  exact(zz _ _).trans_lt a
lemma ccT (Q:Tri K) (z:K) (w E:ℕ)
  (cap:tG Q w<=E):Cap w E (specialize Q z):=by
 intro k h
 rw[a5m] at h ⊢
 have n:Q.coeff k≠0:=by intro a;rw[a,Polynomial.map_zero] at h;exact h rfl
 exact(Nat.add_le_add_right natDegree_map_le _).trans ((ukg Q w k n).trans cap)
omit [CharP K 2] in
lemma dx1 (G:ContactPoly (Polynomial K)) (z:K) (J:ℕ)
  (c:totalDegree G<=J):totalDegree (ubu G z)<=J:=by
 apply upw.mpr
 intro k j h
 simp[ubu,coeff_map,(upw.mp c) k j h]
end
lemma bG5 (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
  (q:1048575*22337<=W+2200*H) (m:many F H e β top)
  (p:F.natDegree<=1) (h:contactDeriv F=0)
  (j:G.natDegree<=2200) (dg:contactDeriv G=0)
  (n:wdeg 1048575 G<=W+11000*e) (l:totalDegree G<=13537)
  (Q:Tri K) (d:Q=F.resultant G 1 2200)
  (r:Q.natDegree<=22337)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (a:tG Q 1048575<=W+2200*H+11000*e)
  (test:check (W+2200*H) H e β top Q=0):
  tG Q 1048575<=W+2200*H:=by
 by_cases zero:e=0
 ·simpa only[zero,mul_zero,add_zero] using a
 obtain⟨S,sz,g⟩:=m.resolve_left zero
 refine dxD Q S _ _ _ sz zz ?_
 intro z o
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=ccT Q z _ _ a
 have b:(specialize Q z).natDegree<=22337:=natDegree_map_le.trans r
 have f:=cuk F G 2200 p j h dg (by decide) z
 rw[<-d] at f
 exact bF4 (ubu F z) (ubu G z) W H e β q oQ (g z o)
  (specialize Q z) (by rw[d,aQ8])
  (urK.uzR _ _ _ n z) (dx1 G z _ l) c b f t
end
section
def al8 (F:ContactPoly (Polynomial K)) (S:Finset K) (H e β:ℕ):Prop:=
 ∀z∈S,0< e->bo3 (ubu F z) H e β
omit [CharP K 2] in
lemma al8.many {F:ContactPoly (Polynomial K)} {S:Finset K} {H e β top:ℕ}
  (r:al8 F S H e β) (b:top< S.card):many F H e β top:=by
 by_cases z:e=0
 ·exact .inl z
 exact .inr ⟨S,b,fun i a=>r i a oQ⟩
omit [CharP K 2] in
lemma dzw (Q:K[X][X]) (P:K[X]) (w E:ℕ)
  (b:P.natDegree<=w) (c:Cap w E Q):(Q.eval P).natDegree<=E:=by
 apply Ew.u7G _ _ _ _ b
 intro i a
 rw[mul_comm i];exact c i a
omit [CharP K 2] in
lemma eqB (h:K[X][X]) (P:K[X]) (w H e:ℕ) (d:P.natDegree<=w) (f:0< e)
  (m:h.coeff 0≠0) (l:(h.coeff 0).natDegree=H) (c:Cap (w+e) H h):
  h.eval P≠0/\(h.eval P).natDegree=H:=by
 have a:(h.eval P).coeff H≠0:=by
  have k:h.eval P=∑ j∈Finset.range (h.natDegree+1),h.coeff j*P^j:=by
   unfold Polynomial.eval
   simpa only[RingHom.id_apply] using h.eval₂_eq_sum_range' (RingHom.id K[X]) (Nat.lt_succ_self h.natDegree) P
  rw[k,finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr oQ)]
  ·rw[pow_zero,mul_one,<-l,coeff_natDegree];exact leadingCoeff_ne_zero.mpr m
  ·intro j _ n
   by_cases z:h.coeff j=0
   ·simp[z]
   have b:=c j z
   have g:0< e*j:=Nat.mul_pos f oQ
   rw[add_mul,mul_comm w j] at b
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    ((Nat.add_le_add_left (natDegree_pow_le_of_le j d) _).trans_lt oQ))
 exact⟨fun z=>a (by rw[z,coeff_zero]),le_antisymm
  (dzw h P _ _ (d.trans (Nat.le_add_right w e)) c) (le_natDegree_of_ne_zero a)⟩
lemma fSR (F G:ContactPoly (Polynomial K)) (S:Finset K) (W H e β:ℕ)
  (r:al8 F S H e β)
  (h:G.natDegree<=2200) (g:wdeg 1048575 G<=W+11000*e)
  (k:tG (F.resultant G 1 2200) 1048575<=W+2200*H)
  (z:K) (j:z∈S) (P:K[X]) (b:P.natDegree<=1048575)
  (a:evalContact (ubu F z) P=0):
  (evalContact (ubu G z) P).natDegree<=W:=by
 by_cases zero:e=0
 ·rw[zero,mul_zero,add_zero] at g
  exact uy6 _ _ (by decide) _ _ b
   (urK.uzR _ _ _ g z)
 have f:0< e:=by omega
 have p:=r z j f
 have c:=ccT _ z _ _ k
 rw[aQ8] at c
 have d:=dzw _ _ _ _ b c
 obtain⟨hn,hd⟩:=eqB _ _ _ _ _ b f p.hn p.hd p.hc
 by_cases n:evalContact (ubu G z) P=0
 ·rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ubu F z) (ubu G z) P 2200 p.slope (natDegree_map_le.trans h) a,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
end
end
end
end ProximityPrize.SubmissionBinaryLower.DC.ulB
end
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB
open Polynomial ubi ubw ucq
section
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι->K[X]} {k:ι->ℕ} {U:Finset ι}
 {S:Finset K} {P:K->K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace auN
variable (p:auN F x y k U S P t H)
set_option maxHeartbeats 2000000 in
lemma hTs [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K->ℕ) (h:ℕ)
  (R:Finset ι) (z:azj E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w) (O:F.natDegree<=1) (L:contactDeriv F=0)
  (a:wdeg w F<=WF) (v:w-1<=WF)
  (hy:∀i,(y i).natDegree<=q) (M:mixed q F<=H)
  (n:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (o:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (g:s%2=0)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:al8 F S (WF-(w-1)) e β):
  ∃A:afD K w (W+11000*e) s q T→ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.aBU s J (T+s*H) d b->K),
   ∀u:afD K w (W+11000*e) s q T,totalDegree (source q T u)<=J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s ->
   (∀i∈R,ahY (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->bsf F (source q T u) x y k U S P t s d b/\bBb x S P t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain⟨av,lv⟩:=z
 obtain⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q O L hy M n tr o qh sj g
 let c:Tri K→ₗ[K] (Rows e (β*2200) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩
 intro u V qn D C f
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain⟨tc,tx⟩:=byT c (stack av at₁) Q f
 obtain⟨tv,tt⟩:=byT av at₁ Q tx
 obtain⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=DG.uv9 F G q H T s M gz
 have I (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:tG Q w<=W+s*(WF-(w-1)):=by
  have B:tG Q w<=W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm]
   simpa only[one_mul] using uu4 F G w WF (W+11000*e) 1 s a gw (by simpa using v)
  have m:=r.many (top:=T+s*H) oQ
  subst w s J
  exact bG5 F G W (WF-(1048575-1)) e β (T+2200*H) lo m O L gs dg gw V Q rfl D I B tc
 refine⟨lt G gs dg V Q rfl qn D I wt tt,lv G gs dg Q rfl D I ?_ C tv,h⟩
 intro j
 by_cases N:Q.coeff j=0
 ·simp[N]
 exact Nat.le_sub_of_add_le ((ukg Q w j N).trans h)
end auN
end
end
section
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open MX Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma hHj {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (f:R->I)
  (c:Finset I) (g:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (wl: ∀ i∈c,∃ r,f r=i/\br r=g)
  (wj: ∀ i,b i≠0 ->
   ∃ r:R,f r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
  (wg:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (wy:Irreducible F) (o:F.natDegree=1) (wn:contactDeriv F=0)
  (_fweight:wdeg w F<=WF) (_hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ws: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wa: ∀ r,k (f r)=2)
  (we: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
  (E:resultant F (source q T u) 1 s≠0)
  (O:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (L: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (U:Finset I) (S:Finset K) (A:K->K[X]) (t:K[X])
  (p:auN F x y k U S A t H)
  (ww:w=1048575) (ss:s=2200) (r:al8 F S (WF-(w-1)) e β)
  (wz:(∀i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) ->
    bsf F (source q T u) x y k U S A t s d d1/\bBb x S A t bonus F (source q T u) /\
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K)) (afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*g*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=
    Da Q' (x i) (y i)+(if i∈c then 2*g else 0)) /\
   ∀ z∉afx,z∈S -> ∀ (B:Finset I),(A z).natDegree<=w->evalContact (ubu F z) (A z)=0 ->
    (∀ i,i∈B↔(A z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈B->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈B then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (A z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wm:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wm u
 have wo:F.coeff 1≠0:=by rw[<-o,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wy.ne_zero
 have wd (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wg]
  have p:=u2Y wm hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wg ▸ wo) (ws i) (L i)
  simpa only[G,source,UL] using p
 obtain⟨fp,mv,wc⟩:=wz wd
 have V (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wa r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wd (f r)
 have wA (i:I) (hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*g)∣Q:=by
  obtain⟨r,hr,hb⟩:=wl i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs wn Gi _ O (V r) (D r)
  rintro⟨a,h⟩
  exact we r (by simp[GU,h])
 have wh (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   o.le Gs wn Gi _ O (V r) (D r)
  rintro⟨a,h⟩
  exact we r (by simp[GU,h])
 have M (r:R):al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))):=by
  have h:=ws (f r)
  rw[wa r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wm (x (f r)) (y (f r)) fc F wg h o wn quartic.le
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (f r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (we r) (M r))
 have wt (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have wq:afx.card<=Fintype.card R*H:=by simpa only[Finset.card_univ] using count
 obtain⟨Q',qn,eq⟩:=a2h x c g Q E wA
 have ln:=bnv x c g
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at O
  rw[eq,natDegree_mul ln qn] at O
  omega
 have wi:tG Q' w+2*g*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,wq,u8K Q _ Q' E eq _ wt,wi,?_,?_⟩
 ·intro i wx
  have hr:=cpG x c g i (y i) Q Q' qn eq
  have ho:OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i):=by
   apply(aOZ E _ _ _).mp
   exact p.line s d d1 G fp i (m i) wx (wd i)
  omega
 ·intro z hz zS B pd wb N wf wp
  let P:=A z
  let n (i:I):=if i∈B then 2*m i else 2*b i
  have wv (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈B
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
     (akf (decode (alw q (T-H)) (v i))) (m i) (L i) (wg ▸ wb) ((N i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   obtain⟨r,hr,dR⟩:=wj i b0
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((N i).mpr eq)
   have wu:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wu]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    o.le Gs wb (M r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (wh r)
  have dG:(evalContact (ubu G z) P).natDegree<=W:=by
   subst w s
   exact fSR F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd wb
  have wr (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   obtain⟨r,hr,_⟩:=wj i hb
   have h:=wa r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS wb B m b N wf wr wv dG wp
  have wk:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s o.le Gs oQ z P wb vanish
  rw[eq,uiw.u89] at wk
  exact(mul_eq_zero.mp wk).resolve_left (b0l x c g z P)
