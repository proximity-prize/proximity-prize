import ProximityPrize.SubmissionBinaryLower.ProjectU73
import ProximityPrize.SubmissionBinaryLower.Squeeze67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JQuart65
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep31673
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucG.H71
open Polynomial ucw A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
set_option maxHeartbeats 1800000
private lemma twice {a b l:F[X]} {x:F}(f:(derivative l).eval x≠0)(g:(Polynomial.X-C x)^2∣a^64*l+b^64):
 a.eval x=0 /\ b.eval x=0:=by
 have d (u:F[X]) (hu:(Polynomial.X-C x)^2∣u) : u.eval x=0 /\ (derivative u).eval x=0:=by
  obtain ⟨z,rfl⟩:=hu;rw[pow_two];simp[derivative_mul]
 obtain ⟨e,h⟩:=d _ g;simp only[map_add,derivative_mul,u0E,zero_mul,zero_add,add_zero,eval_mul,eval_pow] at h;have c:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right f);simp only[eval_add,eval_mul,eval_pow,c,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at e
 exact ⟨c,eq_zero_of_pow_eq_zero e⟩
private lemma height [IsAlgClosed F] {a b d f l M:F[X]} {m:ℕ}(q:a.natDegree<=m)(db:b.natDegree<=m)(w:d.natDegree<=m)(y:f.natDegree<=m)(i:a*f-b*d≠0)(o:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False)(h:∀x:F,(derivative l).eval x≠0)(k:M≠0)(e:M∣a^64*l+b^64)(g:M∣d^64*l+f^64):
 M.natDegree<=2*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=1:=by
  by_contra! bad
  have j:(Polynomial.X-C x)^2∣M:=(le_rootMultiplicity_iff k).mp (by omega)
  obtain ⟨za,zb⟩:=twice (h x) (dvd_trans j e);obtain ⟨zd,zf⟩:=twice (h x) (dvd_trans j g);exact o x za zb zd zf
 have p:M∣a*f-b*d:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots k;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots]
  by_cases z:M.eval x=0
  .have c {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:(a*f-b*d).eval x=0:=by
    have s:=c e;have t:=c g;simp only[eval_add,eval_mul,eval_pow] at s t;apply eq_zero_of_pow_eq_zero (n:=2^6);rw[eval_sub,eval_mul,eval_mul,sub_pow_char_pow _ _ 6,mul_pow,mul_pow];change a.eval x ^64*f.eval x ^64 - b.eval x ^64*d.eval x ^64=0;linear_combination (a.eval x)^64*t-(d.eval x)^64*s
   have pd:=(rootMultiplicity_pos i).mpr (show (a*f-b*d).IsRoot x from v);have:=cap x;omega
  rw[rootMultiplicity_eq_zero z];simp
 exact (natDegree_le_of_dvd p i).trans ((natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
private lemma linDeg {a b l:F[X]}(c:l.natDegree=32)(g:a^64*l+b^64≠0):
 64*a.natDegree<=(a^64*l+b^64).natDegree /\
 64*b.natDegree<=(a^64*l+b^64).natDegree /\ (a^64*l+b^64).natDegree%32=0:=by
 have e:l≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 by_cases z:a=0
 .simp[z,natDegree_pow];omega
 have d:=natDegree_mul (pow_ne_zero 64 z) e;rw[natDegree_pow,c] at d;have f:=natDegree_pow b 64;rcases lt_or_gt_of_ne (show (a^64*l).natDegree≠(b^64).natDegree by omega) with h|h
 .rw[natDegree_add_eq_right_of_natDegree_lt h];omega
 rw[natDegree_add_eq_left_of_natDegree_lt h];omega
private lemma uCHu {l y a b d f:F[X]}(s:Shape l y)(δ:s.δ≠0)(i:a.natDegree=0)(db:b.natDegree=8) :
 (y*(a^64*l+b^64)+(d^64*l+f^64)).natDegree≠520:=by
 let B:=(C s.γ*b^64+d^64)*l+f^64;let R:=s.z*b^64+y*(a^64*l)
 have k:B.natDegree≠528:=by
  have g:Block (C s.γ*b^64+d^64):=
   Block.add ((show Block (b^64) from ⟨b,rfl⟩).sc _) ⟨d,rfl⟩
  obtain ⟨t,eq⟩:=g;unfold B;rw[eq]
  by_cases z:t^64*l+f^64=0
  .rw[z,natDegree_zero];decide
  have:=(linDeg s.dl z).2.2;omega
 have m:R.natDegree<=520:=by
  apply le_trans (natDegree_add_le _ _);have v:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,i,s.dl])
  exact max_le (natDegree_mul_le.trans (by rw[s.dz,natDegree_pow,db]))
   (natDegree_mul_le.trans (by rw[s.dy];omega))
 have c:s.t≠0:=by intro z;have:=s.dt;rw[z,natDegree_zero] at this;omega
 have h:b≠0:=by intro z;rw[z,natDegree_zero] at db;omega
 have deg:(C s.δ*s.t*b^64).natDegree=528:=by
  rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr δ) c) (pow_ne_zero 64 h),
   natDegree_mul (C_ne_zero.mpr δ) c,natDegree_C,s.dt,natDegree_pow,db]
 have j:=dom67 (show B.natDegree≠(C s.δ*s.t*b^64).natDegree by omega)
 have e:y*(a^64*l+b^64)+(d^64*l+f^64)=B+C s.δ*s.t*b^64+R:=by
  unfold B R;linear_combination (b^64)*s.high
 rw[e,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
set_option maxRecDepth 6000
private lemma uC8c (x:BF64)(n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp[BF64.powTwoPow]
 | succ n ih=>rw[BF64.powTwoPow,ih,<-_root_.sq,<-pow_mul,pow_succ']
private lemma uDy8 (η:BF64 →+* F) {b d:F}(e:b≠0)(f:∀ i:ℕ,4 <= i -> i <= 5 ->
   b^65*η (atIndex rowH i)+(d*b^64)*η (atIndex rowY i)+d^65*η (atIndex ueg i)=0):False:=by
 let t:=elt 0x17a91302412705d0;let Δ:=atIndex rowY 4*atIndex ueg 5-atIndex rowY 5*atIndex ueg 4;have k:Δ≠0:=by decide +kernel
 have g:atIndex rowH 4*atIndex ueg 5-atIndex rowH 5*atIndex ueg 4+t*Δ=0:=by
  decide +kernel
 have j:atIndex rowH 4+t*atIndex rowY 4+t^65*atIndex ueg 4≠0:=by
  have h:BF64.powTwoPow t 6=t^64:=uC8c t 6;rw[show t^65=t^64*t from pow_succ _ _,<-h];decide +kernel
 have a:=f 4 le_rfl (by decide)
 have l:=f 5 (by decide) le_rfl
 have c:=congrArg η g;simp only[map_add,map_sub,map_mul,map_zero] at c
 have v:d=η t*b:=by
  apply sub_eq_zero.mp;apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 64 e) ((map_ne_zero η).mpr k));rw[zero_mul];unfold Δ at *;rw[map_sub,map_mul,map_mul] at c ⊢;linear_combination η (atIndex ueg 5)*a-η (atIndex ueg 4)*l-b^65*c
 rw[v,mul_pow] at a;apply j;apply η.injective;simp only[map_add,map_mul,map_pow,map_zero];apply mul_left_cancel₀ (pow_ne_zero 65 e);rw[mul_zero];linear_combination a
private lemma uCS7 (η:BF64 →+* F) {b d f:F[X]}(c:b≠0)(db:b.natDegree=0)(e:d.natDegree=0)(g:f.natDegree<=8)(j:b^65*linear η rowH+(d*b^64)*linear η rowY+d^65*linear η ueg+
  d*f^64+b^64*f=0):False:=by
 obtain ⟨b,rfl⟩:∃u:F,b=C u:=⟨_,eq_C_of_natDegree_eq_zero db⟩;obtain ⟨d,rfl⟩:∃u:F,d=C u:=⟨_,eq_C_of_natDegree_eq_zero e⟩;apply uDy8 η (d:=d) (b:=b) (C_ne_zero.mp c);intro i lo hi;have a:8<2^i/\2^i<64:=by interval_cases i <;> decide
 have z:(f^64).coeff (2^i)=0:=by
  by_contra ne
  obtain ⟨k,h,_⟩:=uiL f 6 _ ne;norm_num at h;omega
 have q:=congrArg (fun p:F[X]=>p.coeff (2^i)) j
 simp only[<-map_pow,<-map_mul,coeff_add,coeff_C_mul,uek,z,
  coeff_eq_zero_of_natDegree_lt (g.trans_lt a.1),mul_zero,add_zero,coeff_zero] at q
 exact q
private lemma core [IsAlgClosed F](η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}(cp:IsCoprime e p)(i:e≠0)(top:489<=max p.natDegree e.natDegree)(dp:p.natDegree<=533)(de:e.natDegree<=533)(dm:m<=25)(da:a.natDegree<=m)(db:b.natDegree<=m)(dd:d.natDegree<=m)(df:f.natDegree<=m)(w:a≠0\/b≠0)(aj:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False)(j:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)(c:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let l:=linear η ueg
 let y:=linear η rowY
 let h:=linear η rowH
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have dl:l.natDegree=32:=udv η ueg 5 (by decide) (by decide +kernel)
 have dy:y.natDegree=32:=udv η rowY 5 (by decide) (by decide +kernel)
 have dh:h.natDegree=512:=degH67 η
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;lia
 obtain ⟨ns,_,_,_,eq⟩:=u5Y (unt η) 0 a b
 obtain ⟨ts,_,_,_,_⟩:=u5Y (unt η) 0 d f
 simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ns ts eq
 have o:N≠0:=by intro z;obtain ⟨_,u,v⟩:=eq z;exact w.elim (· u) (· v)
 have ah:N.natDegree+8<=(y*N+T).natDegree:=rise67 (unt η) ns ts o
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at ah;lia
 change p*N=e*(y*N+T) at c
 change (a*p+b*e)*h+(d*p+f*e)=0 at j
 have k:p≠0:=left_ne_zero_of_mul (show p*N≠0 from c.symm ▸ mul_ne_zero i wn)
 have ae:=congrArg natDegree c
 rw[natDegree_mul k o,natDegree_mul i wn] at ae
 have ar:e.natDegree+8<=p.natDegree:=by lia
 have hp:489<=p.natDegree:=by lia
 have af {r s:F[X]} (ds:s.natDegree<=25) (e0:r*p+s*e=0):r=0/\s=0:=by
  have sz:s=0:=by
   by_contra sn
   have am:p∣s:=cp.symm.dvd_of_dvd_mul_right ⟨-r,by linear_combination e0⟩
   have:=natDegree_le_of_dvd am sn
   lia
  rw[sz,zero_mul,add_zero] at e0
  exact ⟨(mul_eq_zero.mp e0).resolve_right k,sz⟩
 have aa:a*p+b*e≠0:=by
  intro z
  obtain ⟨za,zb⟩:=af (db.trans dm) z
  exact w.elim (· za) (· zb)
 have al:a*f-b*d≠0:=by
  intro z
  rcases w with an|bn
  .have q:a*h+d=0:=by
    apply mul_right_cancel₀ aa
    linear_combination a*j-e*z
   have ab:=natDegree_mul an hn
   rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at ab
   lia
  have q:b*h+f=0:=by
   apply mul_right_cancel₀ aa
   linear_combination b*j+p*z
  have ab:=natDegree_mul bn hn
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at ab
  lia
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,c⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply o;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ i
  rw[mx] at c
  linear_combination -c
 have ao:∀x:F,(derivative l).eval x≠0:=by
  obtain ⟨z,zn,eq⟩:=u1v η
  intro x;unfold l;rw[eq,eval_C];exact zn
 let u:=max (max a.natDegree b.natDegree) (max d.natDegree f.natDegree)
 have mm:M.natDegree<=2*u:=height (m:=u) (by unfold u;lia) (by unfold u;lia)
  (by unfold u;lia) (by unfold u;lia) al aj ao mn ⟨e,mx.trans (mul_comm _ _)⟩
   ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have dn:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul i mn]
 have dt:T.natDegree<=557+M.natDegree:=by
  have t:(y*e).natDegree<=557:=natDegree_mul_le.trans (by lia)
  have h:(p-y*e).natDegree<=557:=(natDegree_sub_le p (y*e)).trans (max_le (by lia) t)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add h le_rfl)
 have ap:64*a.natDegree<=N.natDegree /\ 64*b.natDegree<=N.natDegree /\ N.natDegree%32=0:=linDeg dl o
 have aq:64*d.natDegree<=T.natDegree /\ 64*f.natDegree<=T.natDegree /\ T.natDegree%32=0:=by
  by_cases z:T=0
  .have d0:d=0 /\ f=0:=by
    obtain ⟨_,_,_,_,ez⟩:=u5Y (unt η) 0 d f
    simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ez
    exact (ez z).2
   simp[d0.1,d0.2,z]
  exact linDeg dl z
 have bound:u<=8:=by
  clear*-mm dn dt ar dp ap aq
  unfold u at *
  lia
 have ad:=natDegree_mul aa hn
 rw[eq_neg_of_add_eq_zero_left j,natDegree_neg] at ad
 have lim: (d*p+f*e).natDegree<=541:=by
  apply le_trans (natDegree_add_le _ _)
  unfold u at bound
  exact max_le (natDegree_mul_le.trans (by lia)) (natDegree_mul_le.trans (by lia))
 have ac:(a*p+b*e).natDegree<=29:=by lia
 have ay:M.natDegree<=16:=by lia
 by_cases g:a=0
 .have bn:=w.resolve_left (not_not.mpr g)
  rw[g,zero_mul,zero_add,natDegree_mul bn i] at ac
  have ax:N.natDegree=64*b.natDegree:=by simp[N,g,natDegree_pow]
  have z:N.natDegree=0:=by lia
  have yd:(y*N).natDegree<=32:=natDegree_mul_le.trans (by lia)
  by_cases au:T.natDegree<=32
  .have:=natDegree_add_le (y*N) T
   lia
  rw[natDegree_add_eq_right_of_natDegree_lt (show (y*N).natDegree<T.natDegree by lia)] at ae
  have be:b.natDegree=0/\e.natDegree=0:=by lia
  have av:p.natDegree=512:=by lia
  have ak:d.natDegree=0:=by
   by_contra bad
   have nd:d≠0:=by intro zz;apply bad;rw[zz,natDegree_zero]
   have lf:(f*e).natDegree<=8:=natDegree_mul_le.trans (by unfold u at bound;lia)
   have mx:=natDegree_mul nd k
   rw[g,zero_mul,zero_add,natDegree_mul bn i,
     natDegree_add_eq_left_of_natDegree_lt (show (f*e).natDegree<(d*p).natDegree by lia)] at ad
   lia
  apply uCS7 η (d:=d) (f:=f) bn be.1 ak (by unfold u at bound;lia)
  apply mul_left_cancel₀ i
  rw[mul_zero]
  unfold N T at c
  rw[g,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at c
  rw[g,zero_mul,zero_add] at j
  unfold l y at c
  unfold h at j
  linear_combination b^64*j-d*c
 have bn:b≠0:=by
  intro z
  rw[z,zero_mul,add_zero,natDegree_mul g k] at ac
  lia
 have aw:a.natDegree+p.natDegree=b.natDegree+e.natDegree:=by
  by_contra v
  have ag:=dom67 (show (a*p).natDegree≠(b*e).natDegree by
    rw[natDegree_mul g k,natDegree_mul bn i];exact v)
  rw[natDegree_mul g k,natDegree_mul bn i] at ag
  lia
 have n:a.natDegree=0 /\ b.natDegree=8:=by unfold u at bound;lia
 have nd:N.natDegree=512:=by
  have lt:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,n.1,dl])
  have eq:(b^64).natDegree=512:=by rw[natDegree_pow,n.2]
  unfold N
  rw[natDegree_add_eq_right_of_natDegree_lt (by lia),eq]
 have ai:(unt η).δ≠0:=(map_ne_zero η).mpr
    (show elt 0xbab012093fc9647d≠0 from by decide +kernel)
 have bad:(y*N+T).natDegree≠520:=uCHu (d:=d) (f:=f) (unt η) ai n.1 n.2
 lia
private lemma unU {m:ℕ} {a:F[X]} {x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r /\ r.natDegree<=m-1 /\ (a≠0->0<m):=by obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u);refine ⟨r,e,?_⟩;by_cases b:r=0;{simp[b] at e;simp[b,e]};rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d;exact ⟨by omega,fun _=>by omega⟩
private lemma minimal [IsAlgClosed F](η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}(l:IsCoprime e p)(s:e≠0)(top:489<=max p.natDegree e.natDegree)(r:p.natDegree<=533)(n:e.natDegree<=533)(o:m<=25)(i:a.natDegree<=m)(db:b.natDegree<=m)(j:d.natDegree<=m)(k:f.natDegree<=m)(h:a≠0\/b≠0)(g:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)(c:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 induction m using Nat.strong_induction_on generalizing a b d f with
 | ind m ih=>
  by_cases prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False
  .exact core η l s top r n o i db j k h prim g c
  push Not at prim
  obtain ⟨x,za,zb,zd,zf,_⟩:=prim;obtain ⟨A,ea,ua,ha⟩:=unU za i;obtain ⟨B,eb,ub,hb⟩:=unU zb db;obtain ⟨D,ed,ud,_⟩:=unU zd j;obtain ⟨E,ee,ue,_⟩:=unU zf k;have t:0<m:=h.elim ha hb;apply ih (m-1) (by omega) (by omega) ua ub ud ue
  .exact h.imp (fun q z=>q (by rw[ea,z,mul_zero])) (fun q z=>q (by rw[eb,z,mul_zero]))
  .apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ed,ee] at g;linear_combination g
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x));rw[ea,eb,ed,ee] at c;simp only[mul_pow] at c;linear_combination c
lemma reject (η:BF64 →+* F)
 {e p a b d f:F[X]}(l:IsCoprime e p)(o:e≠0)(top:489<=max p.natDegree e.natDegree)(x:p.natDegree<=533)(v:e.natDegree<=533)(r:a.natDegree<=25)(db:b.natDegree<=25)(s:d.natDegree<=25)(w:f.natDegree<=25)(q:a≠0\/b≠0)(j:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)(i:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let L:=AlgebraicClosure F;let σ:=algebraMap F L;let φ:F[X]→+*L[X]:=mapRingHom σ;have g {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n;have c (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have h (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear;rw[leval_map];have k:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[k];simp[φ]
 apply minimal (m:=25) (a:=φ a) (b:=φ b) (d:=φ d) (f:=φ f)
   (σ.comp η) (l.map φ) (g o) (by rwa[c,c]) (by rwa[c]) (by rwa[c])
   le_rfl (by rwa[c]) (by rwa[c]) (by rwa[c]) (by rwa[c]) (q.imp g g)
 .simpa only[map_add,map_mul,map_pow,map_zero,h] using congrArg φ j
 simpa only[map_add,map_mul,map_pow,h] using congrArg φ i
end
end ProximityPrize.SubmissionBinaryLower.ucG.H71
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.H71
open Polynomial ucw J65 A67
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^64).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%64=i by lia)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^64).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%64≠i by lia),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%64=i
  .have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c;have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6;refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private lemma uvW {A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 64 i A≠0\/residue 64 i B≠0:=by
 have a (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z;have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w;exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 .exact ⟨_,Or.inl (a _ h)⟩
 exact ⟨_,Or.inr (a _ h)⟩
private lemma project {A B a b:F[X]} {i:ℕ}(p e:F[X])(c:residue 64 i A=Polynomial.X^i*a^64)(d:residue 64 i B=Polynomial.X^i*b^64):
 residue 64 i (A*p^64+B*e^64)=Polynomial.X^i*(a*p+b*e)^64:=by rw[residue_add,filterMul,filterMul,c,d];rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2];ring
private lemma minor [PerfectRing F 2](η:BF64 →+* F)
 {A B D E p e:F[X]}(x:A.natDegree<=1663)(dB:B.natDegree<=1663)(dD:D.natDegree<=1663)(dE:E.natDegree<=1663)(dp:p.natDegree<=533)(de:e.natDegree<=533)(o:489<=max p.natDegree e.natDegree)(en:e≠0)(m:IsCoprime (e^64) (p^64))(g:A*linear η ueg+B≠0)(c:(A*p^64+B*e^64)*(linear η rowH)^64+(D*p^64+E*e^64)=0)(k:p*(A*linear η ueg+B)=
  e*(linear η rowY*(A*linear η ueg+B)+(D*linear η ueg+E))):False:=by
 obtain ⟨i,hi⟩:=uvW (A:=A) (B:=B) (by by_contra! h;simp[h.1,h.2] at g)
 obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨f,ef,df⟩:=root i E;let h:=linear η rowH;let y:=linear η rowY;let l:=linear η ueg
 have j:(a*p+b*e)*h+(d*p+f*e)=0:=by
  have q:=congrArg (residue 64 i) c;have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb,project _ _ ed ef,rz,mul_assoc,<-mul_add] at q;have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero);apply eq_zero_of_pow_eq_zero (n:=2^6);rw[add_pow_char_pow _ _ 2,mul_pow];exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) j
 rw[add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide] at up
 let N:=a^64*l+b^64;let T:=d^64*l+f^64;have top:12800<max (p^64).natDegree (e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have w:(A*l+B)*T=(D*l+E)*N:=by
  have t:=A73.uAXP (A:=0) (D:=0) (a:=0) (d:=0) m top (by simp) (x.trans (by decide)) (dB.trans (by decide)) (by simp) (dD.trans (by decide)) (dE.trans (by decide))
   (by simp) (show (a^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (b^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (by simp) (show (d^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (f^64).natDegree<=6400 by rw[natDegree_pow];omega) (by
    unfold form65;change (A*p^64+B*e^64)*h^64+(D*p^64+E*e^64)=0 at c;linear_combination (e^64)^2*((A*p^64+B*e^64)*up-(a^64*p^64+b^64*e^64)*c)) l
  simpa only[form65,zero_mul,zero_add,one_pow,mul_one,N,T] using t
 have s:p*N=e*(y*N+T):=by
  change p*(A*l+B)=e*(y*(A*l+B)+(D*l+E)) at k;apply mul_left_cancel₀ g;change (A*l+B)*_=(A*l+B)*_;linear_combination N*k-e*w
 have nn:a≠0\/b≠0:=by
  rcases hi with u|v
  .exact .inl (by intro zz;apply u;simp[ea,zz])
  exact .inr (by intro zz;apply v;simp[eb,zz])
 have r:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp m
 exact reject η r en o dp de (by omega) (by omega) (by omega) (by omega) nn j s
lemma obstruct [PerfectRing F 2](η:BF64 →+* F)
 {A B D E p e u:F[X]}(q:e≠0)(i:IsCoprime (e^64) (p^64))(r:u=linear η ueg*e^64+p^64)(j:A.natDegree<=1599)(s:B.natDegree<=1599)(t:D.natDegree<=1599)(v:E.natDegree<=1599)(n:p.natDegree<=533)(k:e.natDegree<=533)(c:489<=max p.natDegree e.natDegree)(g:B≠0)(a:linear η ujv*(A*u+B*e^64)+(D*u+E*e^64)=0)(d:p*B=e*E):False:=by
 let y:=linear η rowY;let h:=linear η rowH;let l:=linear η ueg;let V:=A*l+B;let W:=D*l+E;have dy:y.natDegree<=32:=ujC η rowY 5 (by decide)
 have w:l.natDegree<=32:=ujC η ueg 5 (by decide)
 have o:V.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have x:W.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dd:(D+A*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have m:(W+V*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have b:A*l+V=B:=by unfold V;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 apply minor η (j.trans (by decide)) (o.trans (by decide)) dd m n k c q i
 .exact b.symm ▸ g
 .rw[high67 η,r] at a
  change (y+h^64)*(A*(l*e^64+p^64)+B*e^64)+(D*(l*e^64+p^64)+E*e^64)=0 at a;change (A*p^64+V*e^64)*h^64+((D+A*y)*p^64+(W+V*y)*e^64)=0;unfold V W;linear_combination a
 change p*(A*l+V)=e*(y*(A*l+V)+((D+A*y)*l+(W+V*y)))
 have f:(D+A*y)*l+(W+V*y)=E+B*y:=by
  unfold V W;ring_nf;simp[CharTwo.two_eq_zero]
 rw[b,f,mul_comm B y,add_left_comm,CharTwo.add_self_eq_zero,add_zero];exact d
end
end ProximityPrize.SubmissionBinaryLower.ucG.H71
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private lemma uD0w (f:Frame S 64 32768 hiK loK p)(lo:31296<=S.U.natDegree)(hi:S.U.natDegree<=34175)(m:max S.e.natDegree p.natDegree<=533)
 {B:ℕ}(k:533+1599<=B)(no:¬Witness S B)(w:Fin 2->Bool->K[X])(c:∀j i,(w j i).natDegree<=1599)(d:(∑j:Fin 2,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(1-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 2,(w j true+hiK*w j false)*v^j.val*S.U^(1-j.val))=0 at d;rw[Fin.sum_univ_two] at d;change (w 0 true+hiK*w 0 false)*v^0*S.U^1+(w 1 true+hiK*w 1 false)*v^1*S.U^0=0 at d
 have l:S.U∣w 1 true+hiK*w 1 false:=by
  apply f.redU.dvd_of_dvd_mul_right;refine ⟨-(w 0 true+hiK*w 0 false),?_⟩;change _*v=_;linear_combination d
 have h:p*w 1 false=S.e*w 1 true:=by
  let a:=w 1 true;let b:=w 1 false;have n:=c 1 true;have db:=c 1 false;change a.natDegree<=1599 at n;change b.natDegree<=1599 at db;change S.U∣a+hiK*b at l;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have r:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans m) n).trans k))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans m) db).trans k))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=l;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp r).symm
 have g:hiK*(w 0 false*S.U+w 1 false*v)+(w 0 true*S.U+w 1 true*v)=0:=by
  linear_combination d
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have t:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have z:w 1 false=0:=by
  by_contra nz
  have u:=f.eu;rw[f.len] at u;unfold v at g;rw[f.len] at g
  exact H71.obstruct ηK f.en t u (c 0 false) (c 1 false) (c 0 true) (c 1 true)
   (by omega) (by omega) (by omega) nz g h
 have zz:w 1 true=0:=by
  rw[z,mul_zero] at h;exact (mul_eq_zero.mp h.symm).resolve_left f.en
 have q:hiK*w 0 false+w 0 true=0:=by
  apply mul_right_cancel₀ f.un;rw[z,zz] at g;linear_combination g
 have o:w 0 false=0:=by
  by_contra ne
  have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
  have hn:hiK≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
  have s:=natDegree_mul hn ne;rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at s;have:=c 0 true;omega
 rw[o,mul_zero,zero_add] at q;intro j i
 fin_cases j <;> cases i
 .exact o
 .exact q
 .exact z
 .exact zz
lemma Frame.wide71 (f:Frame S 64 32768 hiK loK p)(lo:31296<=S.U.natDegree)(hi:S.U.natDegree<=34175)(k n c r B:ℕ)(ek:k<=1599)(aa:n=1)(ec:c<=533)(a:max S.e.natDegree p.natDegree<=c)(b:533+1599<=B)(l:0<r)(ab:r<=64)(high:32768+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0w f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
section WideLayers71
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {p:K[X]}
open ucw
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
lemma Frame.uD0I (f:Frame S 64 32768 hiK loK p)(d:S.U.Separable)(q:17248<=S.U.natDegree)(o:S.U.natDegree<=65536):
  ∃ M:ℕ,Witness S M /\ 576*M<=2097152+265*S.U.natDegree:=by
 have b:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top;let c:=S.U.natDegree/64;have a:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have m:269<=c /\ 64*c<=S.U.natDegree /\ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=if S.U.natDegree<=34175 then (32768+S.U.natDegree+3*c)/3 else 32768+c
 have l:Witness S M:=by
  unfold M
  split
  case isFalse =>
   have n:=f.jd;apply f.witness;refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
   intro R _ _ σ x y nil hJ _ _;rw[pow_one] at nil;rwa[nil,add_zero]
  by_cases h:31296<=S.U.natDegree
  .exact f.wide71 h (by omega) (3*c) 1 c 3 _ (by omega) rfl (by omega) a
    (by omega) (by decide) (by decide) (by omega) (by omega)
  exact f.witness (f.u8T b 1 c (3*c) 3 _ a (by omega) (by omega)
    (by decide) (by decide) (by omega) (by omega))
 let k:=49*c/43;let N:=(32768+k+45*S.U.natDegree)/49
 have g:=f.ujm d b l c k 45 49 N a
   (by unfold M k;split<;>omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have i:=f.ujm d b g c (2*c) 30 40 R a
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have j:=f.ujm d b i c (9*c) 4 9 T a
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,j,by unfold T;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uA2fMore78 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(l:J≠0)(i:e≠0)(j:A.secondG B=J^(2^4))(h:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U b<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<17248 \/
       576*Mass (A.secondG B) U b<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e l i j h num b ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases m:65536<=S.U.natDegree
 .left;omega
 right
 have k:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 by_cases d:17248<=S.U.natDegree
 .obtain ⟨M,hM,price⟩:=f.uD0I sep d (by omega)
  have:=bound M hM;omega
 let c:=S.U.natDegree/64;let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases g:15776<=S.U.natDegree
 .have cut:=f.uATS g (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by omega) (by decide) (by decide) (by omega) (by omega)
  have pay:=bound _ cut;unfold M c at pay;omega
 have cut:=f.u0e k c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by omega) (by omega)
 have pay:=bound _ cut;unfold M c at pay;omega
lemma uA2fStrict (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(f:J≠0)(c:e≠0)(d:A.secondG B=J^(2^4))(b:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(a:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  36000<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U a<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<17248 \/
       576*Mass (A.secondG B) U a<=2097152+265*(U.natDegree:ℤ)):=by intro U;rcases uA2fMore78 A B J e f c d b num a with hi|p;{exact .inl ((by decide:(36000:ℤ)<=65536).trans hi)};{exact .inr p}
lemma uA2f (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(f:J≠0)(c:e≠0)(d:A.secondG B=J^(2^4))(b:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(a:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U a<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Mass (A.secondG B) U a<=2097152+265*(U.natDegree:ℤ)):=by intro U;rcases uA2fMore78 A B J e f c d b num a with hi|⟨lo,sm|price⟩;{exact Or.inl hi};{exact Or.inr ⟨lo,Or.inl (le_of_lt sm)⟩};{exact Or.inr ⟨lo,Or.inr price⟩}
lemma uA2e (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(f:J≠0)(c:e≠0)(d:A.secondG B=J^(2^4))(b:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(a:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  32767<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U a<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Mass (A.secondG B) U a<=2097152+265*(U.natDegree:ℤ)):=by intro U;rcases uA2f A B J e f c d b num a with hi|lo;{exact .inl ((by decide:(32767:ℤ)<=65536).trans hi)};exact .inr lo
end ProximityPrize.SubmissionBinaryLower.ucG
end
end WideLayers71
end
section
set_option maxHeartbeats 1200000
namespace ugh
end ugh
end
