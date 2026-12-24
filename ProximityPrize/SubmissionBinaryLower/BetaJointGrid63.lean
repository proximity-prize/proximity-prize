import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option Elab.async false
set_option maxRecDepth 6300
set_option maxHeartbeats 3200000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field
open scoped Classical BigOperators
noncomputable section
namespace JointGrid63
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low6)
local notation "Hi" => (linear η high6)
private def vec53:List BF64:=[elt 10791671675667486613,elt 15333871742774600047,
 elt 4559076489600499328,elt 13685908500578007561]
private theorem hi53:readVec η 4 vec53 Hi=1:=by
 rw[read_linear,show dot 4 vec53 high6=1 by decide +kernel,map_one]
private theorem lo53_0:readVec η 4 vec53 (Lo^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 0 low6)=0 by decide +kernel,map_zero]
private theorem lo53_1:readVec η 4 vec53 (Lo^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 1 low6)=0 by decide +kernel,map_zero]
private theorem lo53_2:readVec η 4 vec53 (Lo^(2^2))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 2 low6)=0 by decide +kernel,map_zero]
private theorem split53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048):
  ∃ w:F[X],jet S 4 3=(S.e*p^3)^256+w ∧
   w.natDegree=(denom S 4).natDegree+4224:=by
 let a:=S.e^S.ℓ
 let b:=p^S.ℓ
 let c:=a*b*(Lo*a)^2
 refine ⟨jet S 4 2*Lo+c,?_,?_⟩
 ·have uc:S.U^2=(Lo*a)^2+b^2:=by rw[f.eu,add_pow_char _ _ 2]
  have pure:(S.e*p^3)^256=a*b^3:=by
   unfold a b
   rw[f.len,mul_pow,←pow_mul,←pow_mul,show 3*256=256*3 by decide]
  rw[pure,jet,jet,show 4-3=1 by decide,pow_one,show 4-2=2 by decide,
   pow_succ S.U 2,uc,f.eu]
  change a*((((Lo*a)^2+b^2)*(Lo*a+b)))=a*b^3+(a^2*((Lo*a)^2+b^2)*Lo+c)
  unfold c
  ring
 have ld:(Lo).natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
 have ln:Lo≠0:=by intro e;rw[e,natDegree_zero] at ld;omega
 have jd:(jet S 4 2).natDegree=(denom S 4).natDegree+4096:=
  f.jet_deg dt (by decide)
 have jn:jet S 4 2≠0:=by intro e;rw[e,natDegree_zero] at jd;omega
 have left:(jet S 4 2*Lo).natDegree=(denom S 4).natDegree+4224:=by
  rw[natDegree_mul jn ln,ld,jd]
 have right:c.natDegree<(denom S 4).natDegree+4224:=by
  have t:=f.top
  have da:a.natDegree=256*S.e.natDegree:=by unfold a;rw[natDegree_pow,f.len]
  have db:b.natDegree=256*p.natDegree:=by unfold b;rw[natDegree_pow,f.len]
  have ab:(a*b).natDegree≤a.natDegree+b.natDegree:=natDegree_mul_le
  have la:(Lo*a).natDegree≤128+a.natDegree:=natDegree_mul_le.trans (by rw[ld])
  unfold c
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,denom_deg,f.len]
  omega
 rw[natDegree_add_eq_left_of_natDegree_lt (right.trans_eq left.symm),left]
private theorem mixed53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1)
  (off:Offset53 S 256 4 Hi η vec53 6144) (no:¬Offset53 S 256 4 Hi η vec53 5888):
  ∃ V:ℕ,4224≤V∧V≤5888∧Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S 4
 let P:=(S.e*p^3)^256
 let H:=E*Hi+q
 have t:=f.top
 have pd:p.natDegree=S.e.natDegree+8:=by omega
 have pn:p≠0:=by intro e;rw[e,natDegree_zero] at pd;omega
 have dp:P.natDegree=E.natDegree+6144:=by
  unfold P E
  rw[natDegree_pow,natDegree_mul f.en (pow_ne_zero _ pn),natDegree_pow,pd,denom_deg,f.len]
  omega
 have pt0:Pattern 256 E P 0:=by
  refine ⟨fun i _ h=>False.elim (h (coeff_zero _)),?_⟩
  intro i ni
  rw[coeff_zero,mul_zero]
  apply pure_coeff (S.e*p^3) 8
  unfold E
  rw[denom_deg,f.len]
  omega
 obtain ⟨a,ad⟩:=pt.cancel pt0 5888 6144 dg dp (by decide)
  (by intro i lo hi;exact ⟨by omega,power_gap 12 i (by omega) (by omega)⟩)
 have an:a≠0:=by
  intro ha
  apply no
  refine ⟨q,g,z,pt,rd,?_⟩
  simpa only [ha,map_zero,zero_mul,add_zero] using ad
 obtain ⟨w,eq,wd⟩:=split53 η f dt
 let W:=H+C a*P
 let Q:=q+C a*jet S 4 3
 let A:=E*Hi+Q
 have id:A=W+C a*w:=by
  unfold A Q W H P
  rw[eq,mul_add]
  abel
 have mid:(C a*w).natDegree=E.natDegree+4224:=by rw[natDegree_C_mul an,wd]
 have ne:W.natDegree≠E.natDegree+4224:=by
  intro he
  exact power_gap 12 4224 (by decide) (by decide)
   ((pt.add (pt0.scale a)).degree 4224 he (by decide) (by decide))
 have low:E.natDegree+4224≤A.natDegree:=by
  rw[id]
  rcases lt_or_gt_of_ne ne with sm|lg
  ·rw[natDegree_add_eq_right_of_natDegree_lt (sm.trans_eq mid.symm),mid]
  rw[natDegree_add_eq_left_of_natDegree_lt (mid.trans_lt lg)]
  exact lg.le
 have high:A.natDegree≤E.natDegree+5888:=by
  rw[id]
  exact (natDegree_add_le _ _).trans (max_le ad (by rw[mid];omega))
 have qpack:Packed S 0 (4*S.ℓ) 0 Q:=z.add ((f.jet_pack (by decide)).scale a)
 let V:=A.natDegree-E.natDegree
 have hd:A.natDegree=E.natDegree+V:=by unfold V;omega
 exact ⟨V,by omega,by omega,f.axis53 rfl (by omega) (by omega) (by omega) qpack hd⟩
private theorem step53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1):
  ∃ V:ℕ,16≤V∧(V≤1792∨2304≤V∧V≤3840∨4224≤V∧V≤5888∨6400≤V∧V≤7936)∧
   Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 have pd:p.natDegree<16:=by omega
 have hd:(Hi).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
 have st:=f.start53 (sparse_linear η high6) hd (hi53 η) 4
 have st2:=f.reduce53 (sparse_linear η low6) dt 2 (by decide)
  (lo53_2 η) 7936 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 by_cases mid:Offset53 S 256 4 Hi η vec53 4096
 ·have st1:=f.reduce53 (sparse_linear η low6) dt 1 (by decide)
   (lo53_1 η) 3840 mid (by decide) (by decide) (by
    intro m lo hi
    exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  by_cases sm:Offset53 S 256 4 Hi η vec53 2048
  ·have st0:=f.reduce53 (sparse_linear η low6) dt 0 (by decide)
    (lo53_0 η) 1792 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
   obtain ⟨V,l,u,_,a⟩:=f.finish53 rfl cc pd (by decide) st0
   exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st1
  refine ⟨V,l,.inr (.inl ⟨?_,u⟩),a⟩
  by_contra! hV
  exact sm (off.skip 2048 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
 by_cases upper:Offset53 S 256 4 Hi η vec53 5888
 ·obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) upper
  refine ⟨V,l,.inr (.inr (.inl ⟨?_,u⟩)),a⟩
  by_contra! hV
  exact mid (off.skip 4096 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m lo (by omega)⟩))
 by_cases special:Offset53 S 256 4 Hi η vec53 6144
 ·obtain ⟨V,l,u,a⟩:=mixed53 η f dt d special upper
  exact ⟨V,by omega,.inr (.inr (.inl ⟨l,u⟩)),a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st2
 refine ⟨V,l,.inr (.inr (.inr ⟨?_,u⟩)),a⟩
 by_contra! hV
 exact special (off.skip 6144 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 12 m (by omega) (by omega)⟩))

theorem eight63 (f:Frame S 256 8192 Hi Lo p) (e:S.e.natDegree=0)
  (d:S.U.natDegree=2048):Cut S 1536:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+2048:=by omega
 have v:=(f.axes e (T:=2048) (c:=8) (by omega) (by omega)).2
 obtain ⟨V,lo,hi,w⟩:=step53 η f dt (by omega)
 by_cases sm:V≤127
 ·apply grid (flat S) (flat S) w 0 0 1 15 1 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 80 1 0 127 150 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide

private theorem distinct63 (d:ℕ)
  (choices:d=768 ∨ d=1280 ∨ d=1536 ∨ d=1792 ∨ d=2304 ∨ d=2560 ∨ d=2816 ∨ d=3072):
  Function.Injective (fun z:Fin (1+1) × Fin (80+1) × Fin (0+1) × Fin (127+1) =>
   z.1.val*8192+z.2.1.val*d+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 dsimp only at eq
 rcases choices with h|h|h|h|h|h|h|h <;> rw[h] at eq <;> ext <;> dsimp only <;> omega

theorem ordinary63 (f:Frame S 256 8192 Hi Lo p) (e:S.e.natDegree=0)
  (lo:3≤p.natDegree) (hi:p.natDegree≤12) (ne4:p.natDegree≠4) (ne8:p.natDegree≠8):
  Cut S ((3*S.U.natDegree+146)/4):=by
 have d:S.U.natDegree=256*p.natDegree:=by have h:=f.top;omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (c:=12) (by omega) (by omega)
 apply grid u v (flat S) 1 80 0 127 144 _ (by decide) (by rw[f.len];decide)
 ·exact distinct63 _ (by omega)
 ·omega
 ·decide
end JointGrid63
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
