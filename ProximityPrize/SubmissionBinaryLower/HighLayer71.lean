import ProximityPrize.SubmissionBinaryLower.ProjectU73
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JointMain67
set_option Elab.async false
set_option linter.all false
section

namespace ProximityPrize.SubmissionBinaryLower.ucG.H71
open Polynomial ucw A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
set_option maxHeartbeats 1800000
private theorem twice {a b l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^2∣a^64*l+b^64):
 a.eval x=0 ∧ b.eval x=0:=by
 have roots (u:F[X]) (hu:(Polynomial.X-C x)^2∣u) : u.eval x=0 ∧ (derivative u).eval x=0:=by
  obtain ⟨z,rfl⟩:=hu
  rw[pow_two]
  simp[derivative_mul]
 obtain ⟨e,h⟩:=roots _ dv
 simp only[map_add,derivative_mul,u0E,zero_mul,zero_add,add_zero,eval_mul,eval_pow] at h
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right dl)
 simp only[eval_add,eval_mul,eval_pow,az,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at e
 exact ⟨az,eq_zero_of_pow_eq_zero e⟩
private theorem height [IsAlgClosed F] {a b d f l M:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dd:d.natDegree≤m) (df:f.natDegree≤m)
 (dn:a*f-b*d≠0)
 (prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0→False)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l+b^64) (inT:M∣d^64*l+f^64):
 M.natDegree≤2*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x≤1:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^2∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb⟩:=twice (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf⟩:=twice (dl x) (dvd_trans dv inT)
  exact prim x za zb zd zf
 have sub:M∣a*f-b*d:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:(a*f-b*d).eval x=0:=by
    have s:=vanish inN
    have t:=vanish inT
    simp only[eval_add,eval_mul,eval_pow] at s t
    apply eq_zero_of_pow_eq_zero (n:=2^6)
    rw[eval_sub,eval_mul,eval_mul,sub_pow_char_pow _ _ 6,mul_pow,mul_pow]
    change a.eval x ^64*f.eval x ^64 - b.eval x ^64*d.eval x ^64=0
    linear_combination (a.eval x)^64*t-(d.eval x)^64*s
   have pd:=(rootMultiplicity_pos dn).mpr (show (a*f-b*d).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 exact (natDegree_le_of_dvd sub dn).trans ((natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
private theorem linDeg {a b l:F[X]} (dl:l.natDegree=32) (nn:a^64*l+b^64≠0):
 64*a.natDegree≤(a^64*l+b^64).natDegree ∧
 64*b.natDegree≤(a^64*l+b^64).natDegree ∧ (a^64*l+b^64).natDegree%32=0:=by
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 by_cases z:a=0
 ·simp [z,natDegree_pow];omega
 have a1:=natDegree_mul (pow_ne_zero 64 z) ln
 rw[natDegree_pow,dl] at a1
 have b1:=natDegree_pow b 64
 rcases lt_or_gt_of_ne (show (a^64*l).natDegree≠(b^64).natDegree by omega) with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h];omega
 rw[natDegree_add_eq_left_of_natDegree_lt h];omega
/-- The degree-16 component of the high row cannot disappear against a sum
    of a plain 64th power and a 64th power times the low row. -/
private theorem uCHu {l y a b d f:F[X]} (s:Shape l y) (δ:s.δ≠0)
 (da:a.natDegree=0) (db:b.natDegree=8) :
 (y*(a^64*l+b^64)+(d^64*l+f^64)).natDegree≠520:=by
 let B:=(C s.γ*b^64+d^64)*l+f^64
 let R:=s.z*b^64+y*(a^64*l)
 have rare:B.natDegree≠528:=by
  have pow:Block (C s.γ*b^64+d^64):=
   Block.add ((show Block (b^64) from ⟨b,rfl⟩).sc _) ⟨d,rfl⟩
  obtain ⟨t,eq⟩:=pow
  unfold B
  rw[eq]
  by_cases z:t^64*l+f^64=0
  ·rw[z,natDegree_zero];decide
  have:= (linDeg s.dl z).2.2
  omega
 have low:R.natDegree≤520:=by
  apply le_trans (natDegree_add_le _ _)
  have v:(a^64*l).natDegree≤32:=natDegree_mul_le.trans (by rw[natDegree_pow,da,s.dl])
  exact max_le (natDegree_mul_le.trans (by rw[s.dz,natDegree_pow,db]))
   (natDegree_mul_le.trans (by rw[s.dy];omega))
 have tn:s.t≠0:=by intro z;have:=s.dt;rw[z,natDegree_zero] at this;omega
 have bn:b≠0:=by intro z;rw[z,natDegree_zero] at db;omega
 have deg:(C s.δ*s.t*b^64).natDegree=528:=by
  rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr δ) tn) (pow_ne_zero 64 bn),
   natDegree_mul (C_ne_zero.mpr δ) tn,natDegree_C,s.dt,natDegree_pow,db]
 have core:=dom67 (show B.natDegree≠(C s.δ*s.t*b^64).natDegree by omega)
 have iden:y*(a^64*l+b^64)+(d^64*l+f^64)=B+C s.δ*s.t*b^64+R:=by
  unfold B R
  linear_combination (b^64)*s.high
 rw[iden,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
set_option maxRecDepth 6000
private theorem uC8c (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>rw[BF64.powTwoPow,ih,←_root_.sq,←pow_mul,pow_succ']

/-- The two coefficients outside the short tail exclude a constant first row. -/
private theorem uDy8 (η:BF64 →+* F) {b d:F} (bn:b≠0)
 (eq:∀ i : ℕ, 4 ≤ i → i ≤ 5 →
   b^65*η (atIndex rowH i)+(d*b^64)*η (atIndex rowY i)+d^65*η (atIndex ueg i)=0):False:=by
 let t:=elt 1704914834340382160
 let Δ:=atIndex rowY 4*atIndex ueg 5-atIndex rowY 5*atIndex ueg 4
 have ng:Δ≠0:=by decide +kernel
 have cross:atIndex rowH 4*atIndex ueg 5-atIndex rowH 5*atIndex ueg 4+t*Δ=0:=by
  decide +kernel
 have bad:atIndex rowH 4+t*atIndex rowY 4+t^65*atIndex ueg 4≠0:=by
  have h:BF64.powTwoPow t 6=t^64:=uC8c t 6
  rw[show t^65=t^64*t from pow_succ _ _,←h]
  decide +kernel
 have r4:=eq 4 le_rfl (by decide)
 have r5:=eq 5 (by decide) le_rfl
 have c:=congrArg η cross
 simp only[map_add,map_sub,map_mul,map_zero] at c
 have v:d=η t*b:=by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 64 bn) ((map_ne_zero η).mpr ng))
  rw[zero_mul]
  unfold Δ at *
  rw[map_sub,map_mul,map_mul] at c ⊢
  rw[show b^65=b^64*b from pow_succ _ _,show d^65=d^64*d from pow_succ _ _] at r4 r5
  generalize b^64=b6 at r4 r5 ⊢
  generalize d^64=d6 at r4 r5
  linear_combination η (atIndex ueg 5)*r4-η (atIndex ueg 4)*r5-b6*b*c
 rw[v,mul_pow] at r4
 apply bad
 apply η.injective
 simp only[map_add,map_mul,map_pow,map_zero]
 apply mul_left_cancel₀ (pow_ne_zero 65 bn)
 rw[mul_zero]
 rw[show (η t*b)*b^64=η t*b^65 by rw[show b^65=b*b^64 from pow_succ' _ _];ring] at r4
 generalize b^65=b65 at r4 ⊢
 linear_combination r4

private theorem uCS7 (η:BF64 →+* F) {b d f:F[X]} (bn:b≠0)
 (db:b.natDegree=0) (dd:d.natDegree=0) (df:f.natDegree≤8)
 (eq:b^65*linear η rowH+(d*b^64)*linear η rowY+d^65*linear η ueg+
  d*f^64+b^64*f=0):False:=by
 obtain ⟨b,rfl⟩:∃u:F,b=C u:=⟨_,eq_C_of_natDegree_eq_zero db⟩
 obtain ⟨d,rfl⟩:∃u:F,d=C u:=⟨_,eq_C_of_natDegree_eq_zero dd⟩
 apply uDy8 η (d:=d) (b:=b) (C_ne_zero.mp bn)
 intro i lo hi
 have mid:8<2^i∧2^i<64:=by interval_cases i <;> decide
 have z:(f^64).coeff (2^i)=0:=by
  by_contra ne
  obtain ⟨k,h,_⟩:=uiL f 6 _ ne
  norm_num at h
  omega
 have q:=congrArg (fun p:F[X]=>p.coeff (2^i)) eq
 simp only[←map_pow,←map_mul,coeff_add,coeff_C_mul,uek,z,
  coeff_eq_zero_of_natDegree_lt (df.trans_lt mid.1),mul_zero,add_zero,coeff_zero] at q
 exact q
private theorem core [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:489≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤533) (de:e.natDegree≤533) (dm:m≤25)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dd:d.natDegree≤m) (df:f.natDegree≤m)
 (nz:a≠0∨b≠0)
 (prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0→False)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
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
 have nn:N≠0:=by intro z;obtain ⟨_,u,v⟩:=eq z;exact nz.elim (· u) (· v)
 have grow:N.natDegree+8≤(y*N+T).natDegree:=rise67 (unt η) ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;lia
 change p*N=e*(y*N+T) at high
 change (a*p+b*e)*h+(d*p+f*e)=0 at low
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8≤p.natDegree:=by lia
 have hp:489≤p.natDegree:=by lia
 have openrow {r s:F[X]} (ds:s.natDegree≤25) (e0:r*p+s*e=0):r=0∧s=0:=by
  have sz:s=0:=by
   by_contra sn
   have div:p∣s:=cp.symm.dvd_of_dvd_mul_right ⟨-r,by linear_combination e0⟩
   have:=natDegree_le_of_dvd div sn
   lia
  rw[sz,zero_mul,add_zero] at e0
  exact ⟨(mul_eq_zero.mp e0).resolve_right pn,sz⟩
 have live:a*p+b*e≠0:=by
  intro z
  obtain ⟨za,zb⟩:=openrow (db.trans dm) z
  exact nz.elim (· za) (· zb)
 have det:a*f-b*d≠0:=by
  intro z
  rcases nz with an|bn
  ·have q:a*h+d=0:=by
    apply mul_right_cancel₀ live
    linear_combination a*low-e*z
   have dd':=natDegree_mul an hn
   rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at dd'
   lia
  have q:b*h+f=0:=by
   apply mul_right_cancel₀ live
   linear_combination b*low+p*z
  have dd':=natDegree_mul bn hn
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at dd'
  lia
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 have dl':∀x:F,(derivative l).eval x≠0:=by
  obtain ⟨z,zn,eq⟩:=u1v η
  intro x;unfold l;rw[eq,eval_C];exact zn
 let u:=max (max a.natDegree b.natDegree) (max d.natDegree f.natDegree)
 have mm:M.natDegree≤2*u:=height (m:=u)
  (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  det prim dl' mn ⟨e,mx.trans (mul_comm _ _)⟩ ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have dn:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul en mn]
 have dt:T.natDegree≤557+M.natDegree:=by
  have t:(y*e).natDegree≤557:=natDegree_mul_le.trans (by lia)
  have h:(p-y*e).natDegree≤557:=(natDegree_sub_le p (y*e)).trans (max_le (by lia) t)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add h le_rfl)
 have dn1:64*a.natDegree≤N.natDegree ∧ 64*b.natDegree≤N.natDegree ∧ N.natDegree%32=0:=linDeg dl nn
 have dt1:64*d.natDegree≤T.natDegree ∧ 64*f.natDegree≤T.natDegree ∧ T.natDegree%32=0:=by
  by_cases z:T=0
  ·have d0:d=0 ∧ f=0:=by
    obtain ⟨_,_,_,_,ez⟩:=u5Y (unt η) 0 d f
    simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ez
    exact (ez z).2
   simp [d0.1,d0.2,z]
  exact linDeg dl z
 have bound:u≤8:=by
  clear * - mm dn dt gap dp dn1 dt1
  unfold u at *
  lia
 have lead:=natDegree_mul live hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at lead
 have lim: (d*p+f*e).natDegree≤541:=by
  apply le_trans (natDegree_add_le _ _)
  unfold u at bound
  exact max_le (natDegree_mul_le.trans (by lia)) (natDegree_mul_le.trans (by lia))
 have small:(a*p+b*e).natDegree≤29:=by lia
 have mm':M.natDegree≤16:=by lia
 by_cases az:a=0
 ·have bn:=nz.resolve_left (not_not.mpr az)
  rw[az,zero_mul,zero_add,natDegree_mul bn en] at small
  have dn':N.natDegree=64*b.natDegree:=by simp[N,az,natDegree_pow]
  have z:N.natDegree=0:=by lia
  have yd:(y*N).natDegree≤32:=natDegree_mul_le.trans (by lia)
  by_cases hsmall:T.natDegree≤32
  ·have:=natDegree_add_le (y*N) T
   lia
  rw[natDegree_add_eq_right_of_natDegree_lt (show (y*N).natDegree<T.natDegree by lia)] at hdp
  have be:b.natDegree=0∧e.natDegree=0:=by lia
  have pdeg:p.natDegree=512:=by lia
  have dd0:d.natDegree=0:=by
   by_contra bad
   have nd:d≠0:=by intro zz;apply bad;rw[zz,natDegree_zero]
   have lf:(f*e).natDegree≤8:=natDegree_mul_le.trans (by unfold u at bound;lia)
   have mx:=natDegree_mul nd pn
   rw[az,zero_mul,zero_add,natDegree_mul bn en,
     natDegree_add_eq_left_of_natDegree_lt (show (f*e).natDegree<(d*p).natDegree by lia)] at lead
   lia
  apply uCS7 η (d:=d) (f:=f) bn be.1 dd0 (by unfold u at bound;omega)
  apply mul_left_cancel₀ en
  rw[mul_zero]
  unfold N T at high
  rw[az,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at high
  rw[az,zero_mul,zero_add] at low
  unfold l y at high
  unfold h at low
  rw[show b^65=b^64*b from pow_succ _ _,show d^65=d^64*d from pow_succ _ _]
  generalize b^64=b6 at high ⊢
  generalize d^64=d6 at high ⊢
  generalize f^64=f6 at high ⊢
  linear_combination b6*low-d*high
 have bn:b≠0:=by
  intro z
  rw[z,zero_mul,add_zero,natDegree_mul az pn] at small
  lia
 have same:a.natDegree+p.natDegree=b.natDegree+e.natDegree:=by
  by_contra v
  have both:=dom67 (show (a*p).natDegree≠(b*e).natDegree by
    rw[natDegree_mul az pn,natDegree_mul bn en];exact v)
  rw[natDegree_mul az pn,natDegree_mul bn en] at both
  lia
 have abs:a.natDegree=0 ∧ b.natDegree=8:=by unfold u at bound;lia
 have nd:N.natDegree=512:=by
  have lt:(a^64*l).natDegree≤32:=natDegree_mul_le.trans (by rw[natDegree_pow,abs.1,dl])
  have eq:(b^64).natDegree=512:=by rw[natDegree_pow,abs.2]
  unfold N
  rw[natDegree_add_eq_right_of_natDegree_lt (by lia),eq]
 have nzδ:(unt η).δ≠0:=(map_ne_zero η).mpr
    (show elt 13452271917889840253≠0 from by decide +kernel)
 have bad:(y*N+T).natDegree≠520:=uCHu (d:=d) (f:=f) (unt η) nzδ abs.1 abs.2
 lia
private theorem unU {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩

private theorem hl_cancel_low {R:Type*} [CommRing R] {r p e h A B D E:R}
 (h0:((r*A)*p+(r*B)*e)*h+((r*D)*p+(r*E)*e)=0):
 r*((A*p+B*e)*h+(D*p+E*e))=0:=by
 rw[←h0];ring

private theorem hl_cancel_high {R:Type*} [CommRing R] {r p e l y A B D E:R}
 (h0:p*((r*A)^64*l+(r*B)^64)=e*(y*((r*A)^64*l+(r*B)^64)+((r*D)^64*l+(r*E)^64))):
 r^64*(p*(A^64*l+B^64))=r^64*(e*(y*(A^64*l+B^64)+(D^64*l+E^64))):=by
 rw[mul_pow,mul_pow,mul_pow,mul_pow] at h0
 generalize r^64=q at h0 ⊢
 generalize A^64=a6 at h0 ⊢
 generalize B^64=b6 at h0 ⊢
 generalize D^64=d6 at h0 ⊢
 generalize E^64=e6 at h0 ⊢
 calc q*(p*(a6*l+b6))
   = p*(q*a6*l+q*b6):=by ring
  _ = e*(y*(q*a6*l+q*b6)+(q*d6*l+q*e6)):=h0
  _ = q*(e*(y*(a6*l+b6)+(d6*l+e6))):=by ring

private theorem minimal [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:489≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤533) (de:e.natDegree≤533) (dm:m≤25)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dd:d.natDegree≤m) (df:f.natDegree≤m)
 (nz:a≠0∨b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 induction m generalizing a b d f with
 | zero =>
  by_cases prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0→False
  ·exact core η cp en top dp de dm da db dd df nz prim low high
  push Not at prim
  obtain ⟨x,za,zb,_,_,_⟩:=prim
  obtain ⟨_,_,_,ha⟩:=unU za da
  obtain ⟨_,_,_,hb⟩:=unU zb db
  exact Nat.lt_irrefl 0 (nz.elim ha hb)
 | succ m ih =>
  by_cases prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0→False
  ·exact core η cp en top dp de dm da db dd df nz prim low high
  push Not at prim
  obtain ⟨x,za,zb,zd,zf,_⟩:=prim
  obtain ⟨A,ea,ua,_⟩:=unU za da
  obtain ⟨B,eb,ub,_⟩:=unU zb db
  obtain ⟨D,ed,ud,_⟩:=unU zd dd
  obtain ⟨E,ee,ue,_⟩:=unU zf df
  apply ih (Nat.le_of_succ_le dm) ua ub ud ue
  ·exact nz.imp (fun q z=>q (by rw[ea,z,mul_zero])) (fun q z=>q (by rw[eb,z,mul_zero]))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[mul_zero]
   rw[ea,eb,ed,ee] at low
   exact hl_cancel_low low
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ed,ee] at high
  exact hl_cancel_high high
theorem reject (η:BF64 →+* F)
 {e p a b d f:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:489≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤533) (de:e.natDegree≤533)
 (da:a.natDegree≤25) (db:b.natDegree≤25) (dd:d.natDegree≤25) (df:f.natDegree≤25)
 (nz:a≠0∨b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply minimal (m:=25) (a:=φ a) (b:=φ b) (d:=φ d) (f:=φ f)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (nz.imp nn nn)
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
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
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by lia)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by lia),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64∧64*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 64 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem uvW {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 64 i A≠0∨residue 64 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩


private theorem project {A B a b:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 64 i A=Polynomial.X^i*a^64)
 (eb:residue 64 i B=Polynomial.X^i*b^64):
 residue 64 i (A*p^64+B*e^64)=Polynomial.X^i*(a*p+b*e)^64:=by
 rw[residue_add,filterMul,filterMul,ea,eb]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2]
 ring
private theorem minor [PerfectRing F 2] (η:BF64 →+* F)
 {A B D E p e:F[X]}
 (dA:A.natDegree≤1663) (dB:B.natDegree≤1663)
 (dD:D.natDegree≤1663) (dE:E.natDegree≤1663)
 (dp:p.natDegree≤533) (de:e.natDegree≤533) (large:489≤max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (live:A*linear η ueg+B≠0)
 (eq:(A*p^64+B*e^64)*(linear η rowH)^64+(D*p^64+E*e^64)=0)
 (mix:p*(A*linear η ueg+B)=
  e*(linear η rowY*(A*linear η ueg+B)+(D*linear η ueg+E))):False:=by
 obtain ⟨i,hi⟩:=uvW (A:=A) (B:=B) (by by_contra! h;simp [h.1,h.2] at live)
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η ueg
 have low:(a*p+b*e)*h+(d*p+f*e)=0:=by
  have q:=congrArg (residue 64 i) eq
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb,project _ _ ed ef,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide] at up
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have top:12800<max (p^64).natDegree (e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have rel:(A*l+B)*T=(D*l+E)*N:=by
  have rel0:=A73.uAXP (A:=0) (D:=0) (a:=0) (d:=0) cp top (by simp) (dA.trans (by decide)) (dB.trans (by decide)) (by simp) (dD.trans (by decide)) (dE.trans (by decide))
   (by simp) (show (a^64).natDegree≤6400 by rw[natDegree_pow];omega)
   (show (b^64).natDegree≤6400 by rw[natDegree_pow];omega)
   (by simp) (show (d^64).natDegree≤6400 by rw[natDegree_pow];omega)
   (show (f^64).natDegree≤6400 by rw[natDegree_pow];omega) (by
    unfold form65
    change (A*p^64+B*e^64)*h^64+(D*p^64+E*e^64)=0 at eq
    linear_combination (e^64)^2*((A*p^64+B*e^64)*up-(a^64*p^64+b^64*e^64)*eq)) l
  simpa only[form65,zero_mul,zero_add,one_pow,mul_one,N,T] using rel0
 have link:p*N=e*(y*N+T):=by
  change p*(A*l+B)=e*(y*(A*l+B)+(D*l+E)) at mix
  apply mul_left_cancel₀ live
  change (A*l+B)*_=(A*l+B)*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0:=by
  rcases hi with u|v
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  exact .inr (by intro zz;apply v;simp [eb,zz])
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp cp
 exact reject η small en large dp de (by omega) (by omega) (by omega) (by omega) nn low link
theorem obstruct [PerfectRing F 2] (η:BF64 →+* F)
 {A B D E p e u:F[X]}
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (eu:u=linear η ueg*e^64+p^64)
 (dA:A.natDegree≤1599) (dB:B.natDegree≤1599)
 (dD:D.natDegree≤1599) (dE:E.natDegree≤1599)
 (dp:p.natDegree≤533) (de:e.natDegree≤533) (large:489≤max p.natDegree e.natDegree)
 (cn:B≠0)
 (eq:linear η ujv*(A*u+B*e^64)+(D*u+E*e^64)=0)
 (mix:p*B=e*E):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η ueg
 let V:=A*l+B
 let W:=D*l+E
 have dy:y.natDegree≤32:=ujC η rowY 5 (by decide)
 have dl:l.natDegree≤32:=ujC η ueg 5 (by decide)
 have dv:V.natDegree≤1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dw:W.natDegree≤1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dd:(D+A*y).natDegree≤1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree≤1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:A*l+V=B:=by unfold V;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 apply minor η (dA.trans (by decide)) (dv.trans (by decide)) dd dg dp de large en cp
 ·exact ident.symm ▸ cn
 ·rw[high67 η,eu] at eq
  change (y+h^64)*(A*(l*e^64+p^64)+B*e^64)+(D*(l*e^64+p^64)+E*e^64)=0 at eq
  change (A*p^64+V*e^64)*h^64+((D+A*y)*p^64+(W+V*y)*e^64)=0
  unfold V W
  linear_combination eq
 change p*(A*l+V)=e*(y*(A*l+V)+((D+A*y)*l+(W+V*y)))
 have sub:(D+A*y)*l+(W+V*y)=E+B*y:=by
  unfold V W;ring_nf;simp[CharTwo.two_eq_zero]
 rw[ident,sub,mul_comm B y,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 exact mix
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
private theorem uD0w (f:Frame S 64 32768 hiK loK p)
 (lo:31296≤S.U.natDegree) (hi:S.U.natDegree≤34175)
 (cc:max S.e.natDegree p.natDegree≤533)
 {B:ℕ} (cheap:533+1599≤B) (no:¬Witness S B)
 (w:Fin 2→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤1599)
 (eq:(∑j:Fin 2,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(1-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 2,(w j true+hiK*w j false)*v^j.val*S.U^(1-j.val))=0 at eq
 rw[Fin.sum_univ_two] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^1+(w 1 true+hiK*w 1 false)*v^1*S.U^0=0 at eq
 have div:S.U∣w 1 true+hiK*w 1 false:=by
  apply f.redU.dvd_of_dvd_mul_right
  refine ⟨-(w 0 true+hiK*w 0 false),?_⟩
  change _*v=_
  linear_combination eq
 have mix:p*w 1 false=S.e*w 1 true:=by
  let a:=w 1 true
  let b:=w 1 false
  have da:=dw 1 true
  have db:=dw 1 false
  change a.natDegree≤1599 at da
  change b.natDegree≤1599 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*(w 0 false*S.U+w 1 false*v)+(w 0 true*S.U+w 1 true*v)=0:=by
  linear_combination eq
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have cp:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have z:w 1 false=0:=by
  by_contra nz
  have u:=f.eu
  rw[f.len] at u
  unfold v at rel
  rw[f.len] at rel
  exact H71.obstruct ηK f.en cp u (dw 0 false) (dw 1 false) (dw 0 true) (dw 1 true)
   (by omega) (by omega) (by omega) nz rel mix
 have zz:w 1 true=0:=by
  rw[z,mul_zero] at mix
  exact (mul_eq_zero.mp mix.symm).resolve_left f.en
 have q:hiK*w 0 false+w 0 true=0:=by
  apply mul_right_cancel₀ f.un
  rw[z,zz] at rel
  linear_combination rel
 have z0:w 0 false=0:=by
  by_contra ne
  have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
  have hn:hiK≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
  have diff:=natDegree_mul hn ne
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at diff
  have:=dw 0 true
  omega
 rw[z0,mul_zero,zero_add] at q
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact q
 ·exact z
 ·exact zz

theorem Frame.wide71 (f:Frame S 64 32768 hiK loK p)
 (lo:31296≤S.U.natDegree) (hi:S.U.natDegree≤34175)
 (k n c r B:ℕ) (ek:k≤1599) (ene:n=1) (ec:c≤533)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:533+1599≤B) (pos:0<r) (low:r≤64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤32768+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤32768:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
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
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0w f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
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
theorem Frame.uD0I (f:Frame S 64 32768 hiK loK p)
  (sep:S.U.Separable) (lo:17248≤S.U.natDegree) (hi:S.U.natDegree≤65536):
  ∃ M:ℕ, Witness S M ∧ 576*M≤2097152+265*S.U.natDegree:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree p.natDegree≤c:=by unfold c;omega
 have cl:269≤c ∧ 64*c≤S.U.natDegree ∧ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=if S.U.natDegree≤34175 then (32768+S.U.natDegree+3*c)/3 else 32768+c
 have ini:Witness S M:=by
  unfold M
  split
  case isFalse =>
   have dj:=f.jd
   apply f.witness
   refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
   intro R _ _ σ x y nil hJ _ _
   rw[pow_one] at nil
   rwa[nil,add_zero]
  by_cases h:31296≤S.U.natDegree
  ·exact f.wide71 h (by omega) (3*c) 1 c 3 _ (by omega) rfl (by omega) cc
    (by omega) (by decide) (by decide) (by omega) (by omega)
  exact f.witness (f.u8T hd 1 c (3*c) 3 _ cc (by omega) (by omega)
    (by decide) (by decide) (by omega) (by omega))
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have step1:=f.ujm sep hd ini c k 45 49 N cc
   (by unfold M k;split<;>omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have step2:=f.ujm sep hd step1 c (2*c) 30 40 R cc
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.ujm sep hd step2 c (9*c) 4 9 T cc
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,last,by unfold T;omega⟩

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
theorem tail16x78 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536≤(U.natDegree:ℤ) ∨ (U.natDegree:ℤ)≤17248 ∨
    1088*Mass (A.secondG B) U sites≤2097152+529*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:65536≤S.U.natDegree
 ·left;omega
 right
 by_cases lo:S.U.natDegree≤17248
 ·left;omega
 right
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 obtain ⟨M,hM,price⟩:=f.uD0I sep (by omega) (by omega)
 let N:=(32768+17*c+8*S.U.natDegree)/17
 have cut:=f.ujm sep hd hM c (17*c) 8 17 N cc (by unfold c;omega)
   (by unfold N c;omega) (by decide) (by decide) (by unfold N;omega) (by omega)
 have pay:=bound N cut
 unfold N c at pay
 omega

theorem tail16aux79 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536≤(U.natDegree:ℤ) ∨ (U.natDegree:ℤ)<17248 ∨
    4096*Mass (A.secondG B) U sites≤2097152+2131*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:65536≤S.U.natDegree
 ·left;omega
 right
 by_cases lo:S.U.natDegree<17248
 ·left;omega
 right
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 obtain ⟨M,hM,price⟩:=f.uD0I sep (by omega) (by omega)
 let N:=(32768+19*c+33*S.U.natDegree)/64
 have cut:=f.ujm sep hd hM c (19*c) 33 64 N cc (by unfold c;omega)
   (by unfold N c;omega) (by decide) (by decide) (by unfold N;omega) (by omega)
 have pay:=bound N cut
 unfold N c at pay
 omega

theorem uA2fStrict (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) ∧
     ((U.natDegree:ℤ)<17248 ∨
       576*Mass (A.secondG B) U sites≤2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:65536≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 by_cases wide:17248≤S.U.natDegree
 ·obtain ⟨M,hM,price⟩:=f.uD0I sep wide (by omega)
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases mid:15776≤S.U.natDegree
 ·have cut:=f.uATS mid (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by omega) (by decide) (by decide) (by omega) (by omega)
  have pay:=bound _ cut
  unfold M c at pay
  omega
 have cut:=f.u0e hd c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by omega) (by omega)
 have pay:=bound _ cut
 unfold M c at pay
 omega

theorem uA2f (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  65536≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) ∧
     ((U.natDegree:ℤ)≤17248 ∨
       576*Mass (A.secondG B) U sites≤2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases uA2fStrict A B J e jn en gd ed num sites with hi|⟨lo,sm|price⟩
 ·exact Or.inl hi
 ·exact Or.inr ⟨lo,Or.inl (le_of_lt sm)⟩
 ·exact Or.inr ⟨lo,Or.inr price⟩

theorem uA2e (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  32767≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) ∧
     ((U.natDegree:ℤ)≤17248 ∨
       576*Mass (A.secondG B) U sites≤2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases uA2f A B J e jn en gd ed num sites with hi|lo
 ·exact .inl ((by decide:(32767:ℤ)≤65536).trans hi)
 exact .inr lo
end ProximityPrize.SubmissionBinaryLower.ucG
end
end WideLayers71
end

section
set_option maxHeartbeats 1200000
namespace ugh
end ugh
end
