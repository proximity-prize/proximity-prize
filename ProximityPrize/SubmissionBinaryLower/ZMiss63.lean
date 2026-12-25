import ProximityPrize.SubmissionBinaryLower.ZRootSupport63
set_option linter.all false

set_option Elab.async false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
def MassPrice63 (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:Split60 S η p) {R:Finset L},
   Joint S R → 4*R.card≤512+3*S.U.natDegree ∧ 5*R.card≤1024+3*S.U.natDegree ∧ 6*R.card≤1536+3*S.U.natDegree

theorem finish_jet63 [IsAlgClosed F] (price:MassPrice63 F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤390000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (simple:∀ x,B.eval x=0→D.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   (s.card+2*exc.card+16*triples.card+2*outside.card≤512+h ∧
    2*s.card+2*exc.card+16*triples.card+2*outside.card≤1024+h ∧
    3*s.card+2*exc.card+16*triples.card+2*outside.card≤1536+h):=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet60 η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=der_order48 B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (derivative_odd60 g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=> M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (Narrow62.sep62 η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:Joint S T:=by
  intro x hx
  obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩
  intro ex
  obtain ⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have inc:R⊆T:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(hit x hx).1⟩
 have tr:=Finset.card_le_card inc
 have ts:T⊆U:=Finset.filter_subset _ _
 have miss:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x hx
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2≤g.rootMultiplicity x:=by
  obtain ⟨mem,miss⟩:=Finset.mem_sdiff.mp hx
  have ne:M.eval x≠0:=fun e=>miss (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra bad;exact ne (simple x (bz x mem) bad)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg)
   obtain ⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=even60 x
  omega
 let V:=U \ T
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) (outside ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine ⟨away,Finset.disjoint_left.mpr ?_⟩
  intro x hx hm
  obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,domain x hx⟩)
 have aux (x:F) (hx:x∈outside ∪ V):
   2+(if x∈outside ∩ V then 2 else 0)≤g.rootMultiplicity x:=by
  by_cases a:x∈outside
  ·have:=awayloss x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a)
  simp [a,this]
 have total:=sum_multiplicities_le_degree g ((((s ∪ exc) \ R) ∪ triples) ∪ (outside ∪ V))
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum aux)).trans total
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at more
 have eq1:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have eq2:(outside ∪ V).filter (fun x=>x∈outside ∩ V)=outside ∩ V:=by ext;simp;tauto
 rw[eq1,eq2,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have both:=Finset.card_union_add_card_inter outside V
 change V.card=S.U.natDegree-T.card at miss
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 obtain ⟨tiny,low,high⟩:=price f ext
 right
 clear * - more inter inter2 inter3 tr tiny low high dy both miss uc us bd
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
