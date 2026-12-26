/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadGeneric6470
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6402DimensionBudget
open BinaryQuadMultipliers6470 (mult mult_le)
open BinaryQuadGeneric6470 (fit sum_fit_eq between)
open BinaryQuadGeneric6470 (qlb qlb_ge_secant qlb_le_exact)
open scoped BigOperators
abbrev A:ℕ:=1477300
structure Plan where
 lo:ℚ
 hi:ℚ
 m:ℕ
 s:ℕ
 d:ℕ
 knee:ℕ
 W:ℕ
 WFhi:ℕ
 T:ℕ
 scale:ℕ
 offset:ℕ
 delta:ℚ
 ua:ℕ
 vf:ℕ
def rankFee (p:Plan) (k:ℕ):ℕ:=
 fmR (mult p.m p.d p.knee k) p.s-fmR (mult p.m p.d p.knee k-k) (p.s-2)
theorem rankFee_eq (p:Plan) (k:ℕ):rankFee p k=
 rankKerD (mult p.m p.d p.knee k) p.s-rankKerD (mult p.m p.d p.knee k-k) (p.s-2):=by
 simp only[rankFee,fmR_eq]
def pt (p:Plan) (k:ℕ) (hit:Bool):Prop:=
 p.scale*rankFee p k+(p.m*p.m)*fit hit p.ua≤p.offset+(p.m*p.m)*(p.vf*fit hit (2*k-1))
instance (p:Plan) (k:ℕ) (b:Bool):Decidable (pt p k b):=inferInstanceAs (Decidable (_≤_))
def pts (p:Plan):Bool:=(List.range (p.m+1)).all fun k=>decide (pt p k false)&&decide (pt p k true)
private theorem fee_constant (p:Plan) (h:2≤p.knee∧p.knee≤p.m) (k:ℕ) (hk:p.m≤k):
 rankFee p k=rankKerD (p.m-p.d) p.s:=by
 rw[rankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans hk)]
 simp[rankKerD]
theorem point_sound (p:Plan) (h:2≤p.knee∧p.knee≤p.m) (ok:pts p=true) (k:ℕ) (b:Bool):pt p k b:=by
 have small (a:ℕ) (ha:a≤p.m):pt p a b:=by
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp ok) a (List.mem_range.mpr (by omega)))
  cases b
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤p.m
 ·exact small k hk
 ·have u:=small p.m le_rfl
  unfold pt at u ⊢
  rw[fee_constant p h k (by omega),←fee_constant p h p.m le_rfl]
  apply u.trans
  gcongr
  cases b<;>simp[fit]<;>omega
def raw (p:Plan) (c:ℚ):ℚ:= -(p.ua:ℚ)*A+p.vf*((c-1)*wY+1)
def obj (p:Plan) (c:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(((p.m*p.m:ℕ):ℚ)*p.scale)+raw p c/((N:ℚ)*p.scale)
def Corners (p:Plan):Prop:=obj p p.lo<qlb p.W 2 p.m p.s p.lo ∧ obj p p.hi<qlb p.W 2 p.m p.s p.hi
private theorem normalized {n ms sc u v off rhs:ℚ} (hn:0<n) (hm:0<ms) (hsc:0<sc)
 (h:sc*u≤n*off+ms*rhs):u/(n*ms)≤off/(ms*sc)+rhs/(n*sc):=by
 field_simp[ne_of_gt hn,ne_of_gt hm,ne_of_gt hsc]
 nlinarith only [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hn.le (mul_nonneg hm.le hsc.le)),h]
theorem spatial {I:Type*} [Fintype I] [DecidableEq I] (n:Fintype.card I=N)
 (p:Plan) (knee:2≤p.knee∧p.knee≤p.m) (hk:pts p=true) (ep:Corners p) (span:p.lo<p.hi)
 (spos:0<p.scale) (k:I→ℕ) (S:Finset I) (c:ℚ) (lo:p.lo≤c) (hi:c≤p.hi)
 (many:A≤S.card) (fit₁:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1):
 p.delta+(∑ i,(rankFee p (k i):ℚ))/((N:ℚ)*((p.m*p.m:ℕ):ℚ))<qlb p.W 2 p.m p.s c:=by
 classical
 let M:=p.m*p.m
 have dot:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>point_sound p knee hk (k i) (decide (i∈S)))
 simp only[pt,Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at dot
 have rat:(p.scale:ℚ)*(∑ i,(rankFee p (k i):ℚ))+ (M:ℚ)*(S.card*p.ua) ≤
   (N:ℚ)*p.offset + (M:ℚ)*(p.vf*(∑ i∈S,((2*k i-1:ℕ):ℚ))):=by
  exact_mod_cast dot
 have b:=mul_le_mul_of_nonneg_left fit₁ (Nat.cast_nonneg (α:=ℚ) p.vf)
 have a:=mul_le_mul_of_nonneg_right (by exact_mod_cast many:(A:ℚ)≤S.card) (Nat.cast_nonneg (α:=ℚ) p.ua)
 have rr:(p.scale:ℚ)*(∑ i,(rankFee p (k i):ℚ))≤ (N:ℚ)*p.offset+(M:ℚ)*raw p c:=by
   unfold raw
   have bm:=mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℚ) M)
   have am:=mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℚ) M)
   nlinarith only [rat,bm,am]
 have mpos:0<p.m:=by omega
 have mm:(0:ℚ)<M:=by dsimp[M];exact_mod_cast Nat.mul_pos mpos mpos
 have norm:=normalized (n:=(N:ℚ)) (ms:=(M:ℚ)) (sc:=(p.scale:ℚ)) (v:=0)
   (by norm_num[N]) mm (by exact_mod_cast spos) rr
 let t:=(c-p.lo)/(p.hi-p.lo)
 have den:0<p.hi-p.lo:=sub_pos.mpr span
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have hx:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[den.ne'];ring
 have aff:obj p c=(1-t)*obj p p.lo+t*obj p p.hi:=by rw[hx];unfold obj raw;ring
 have sec:=qlb_ge_secant p.W 2 p.m p.s mpos lo hi span
 have lt:obj p c<qlb p.W 2 p.m p.s c:=by rw[aff];exact (between t0 t1 ep.1 ep.2).trans_le sec
 unfold obj at lt
 dsimp only[M] at norm
 linarith only[norm,lt]
end ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
