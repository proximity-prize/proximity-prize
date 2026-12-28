import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace utN
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
variable {P:ℕ} {h l:F[X]}
private theorem uCGQ (f:Frame S P D h l p) (e0:S.e.natDegree=0) (miss:p.coeff 3=0) :
  ∃ q:F[X],q.natDegree<= p.natDegree /\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree /\
   Universal S 1 (h+q)/\Universal S 1 (l+q^P)/\q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[<-eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[<-aa,natDegree_C_mul zn],
  by rw[<-bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_,by simp[q,coeff_C_mul,miss]⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
private theorem four_rank (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (miss:p.coeff 3=0)
  (small:2^b*p.natDegree<2^s)
  (top1:2^a*S.U.natDegree<=2^(k+m)) (top2:2^b*S.J.natDegree<=2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) -> List BF64)
  (len:∀ i,s+(w i).length<=j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=uCGQ f e0 miss
 have sq:Sparse q:=by
  intro n pos nc
  have tn: n<=4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact False.elim (nc qeq)
  ·exact ⟨2,rfl⟩
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((ueW η lo).add (sq.twist j)).twist _
  ·exact ((ueW η hi).add sq).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= a by omega))).trans top1
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= b by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,<-ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,<-ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<= b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def u6l:Ix->List BF64:=
 Sum.elim ![[elt 0x3e3ade09d2d121c2,elt 0x98eb5d40d464bac4,elt 0x9f3f033500795e86,elt 0x3fbce990e0a1cf84,elt 0x7fbddd7bacf2ed9,elt 0xa11257d68706d450],[elt 0x465bbdda54ea87fc,elt 0x9970356d3b143c4b,elt 0x60d8ca9bc8c8d45f,elt 0xd1534dd4d0bf1392,elt 0x4dabc4b0d01537d4,elt 0xedba0f3f02f83bff],[elt 0xec1aee0e43bcef06,elt 0x791b1433405de5d5,elt 0x7b8199f18bcf3c51,elt 0x3d60f489e307674a,elt 0x44464e074b5ad8b4,elt 0xafb4a5b82586d166],[elt 0x6e7a546dc34bdfd8,elt 0x7f51ebc051873053,elt 0xa25b09a9c8b9e368,elt 0xe99356be2846a22c,elt 0x70642970d676510f,elt 0x50cec32802402fcb]]
  ![[elt 0x9dcd2d3f85275498,elt 0x512989b8b004dd1e,elt 0x62d177cbf09b230a,elt 0x947b5c032f79df75,elt 0xd9ede797f151c820,elt 0xdf33d230e9aa8580],[elt 0x50d286b9cb24a21e,elt 0xf03843a6165e0699,elt 0xc95938c5a96494fd,elt 0xdae500536f6216f4,elt 0xdc87d32228ba5e98,elt 0xa3def0c49cf7408f]]
private def uBfq:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private theorem uAAE:labels 3 1 low7 high7 (Sum.inl 0)=uBfq:=by decide +kernel
private def uBfr:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private theorem uAAF:labels 3 1 low7 high7 (Sum.inl 1)=uBfr:=by decide +kernel
private def uBfs:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private theorem uAAG:labels 3 1 low7 high7 (Sum.inl 2)=uBfs:=by decide +kernel
private def uBft:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private theorem uAAH:labels 3 1 low7 high7 (Sum.inl 3)=uBft:=by decide +kernel
private def uBfu:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private theorem uAAI:labels 3 1 low7 high7 (Sum.inr 0)=uBfu:=by decide +kernel
private def uBfv:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private theorem uAAJ:labels 3 1 low7 high7 (Sum.inr 1)=uBfv:=by decide +kernel
private theorem uDIZ:∀ t:Ix,dot 3 (u6l (Sum.inl 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIa:∀ t:Ix,dot 3 (u6l (Sum.inl 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIb:∀ t:Ix,dot 3 (u6l (Sum.inl 2)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIc:∀ t:Ix,dot 3 (u6l (Sum.inl 3)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDId:∀ t:Ix,dot 3 (u6l (Sum.inr 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIe:∀ t:Ix,dot 3 (u6l (Sum.inr 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
theorem rank72 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low7 high7 3 1 8 5 3 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) u6l
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIZ
 ·exact uDIa
 ·exact uDIb
 ·exact uDIc
 ·exact uDId
 ·exact uDIe
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def uvg:Ix->List BF64:=
 Sum.elim ![[elt 0x512eac2a560ff72a,elt 0x8e1f85b33779097b,elt 0x896258379bc6427d,elt 0xb871b09e17d9fcfc,elt 0xae982a406462036e,elt 0xa78361caa9124e8a],[elt 0x8c0834f178c38f9d,elt 0xaf45092d5ef79653,elt 0x167142229cac4896,elt 0x228125af054167e8,elt 0x9c74511c8a6a91f1,elt 0x9df89dadf35c5b17],[elt 0x94bda33aca1057e0,elt 0xe44aaa851a591a75,elt 0x1c3f2e709e20d8a5,elt 0x4338e0f0fd6b1b7,elt 0x93ffe96f7526ff0,elt 0x450d3cf59c3ed90b]]
  ![[elt 0xbed0920e5b38afeb,elt 0x2ac5a9d8eaa52a96,elt 0xd4e316956ece834c,elt 0x704c6883571a3a45,elt 0x7628e15468cc1616,elt 0xa7aa76567001c84d],[elt 0x8f0bbfb8d6534af3,elt 0xd70f2adeb4198a81,elt 0x7edc3bbc6c332d1b,elt 0x95f5abd4cf98bcfe,elt 0xd3558efff482ce05,elt 0x1968318840174bf2],[elt 0xecc1c6caa45ab403,elt 0x769a19fa7008a939,elt 0xb45570896eaff800,elt 0x4a3e065df31b9c5b,elt 0xb289690c0f7738b0,elt 0x3e82c5c10e969a6f]]
private def uAa1:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
private theorem uxy:labels 2 2 low8 high8 (Sum.inl 0)=uAa1:=by decide +kernel
private def uAa2:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26]
private theorem uxz:labels 2 2 low8 high8 (Sum.inl 1)=uAa2:=by decide +kernel
private def uAa3:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64]
private theorem ux1:labels 2 2 low8 high8 (Sum.inl 2)=uAa3:=by decide +kernel
private def uAa4:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,elt 1]
private theorem ux2:labels 2 2 low8 high8 (Sum.inr 0)=uAa4:=by decide +kernel
private def uBf8:List BF64:=[0,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private theorem uAAK:labels 2 2 low8 high8 (Sum.inr 1)=uBf8:=by decide +kernel
private def uBf9:List BF64:=[0,0,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private theorem uAAL:labels 2 2 low8 high8 (Sum.inr 2)=uBf9:=by decide +kernel
private theorem uDIk:∀ t:Ix,dot 4 (uvg (Sum.inl 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIl:∀ t:Ix,dot 4 (uvg (Sum.inl 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIm:∀ t:Ix,dot 4 (uvg (Sum.inl 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIn:∀ t:Ix,dot 4 (uvg (Sum.inr 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIo:∀ t:Ix,dot 4 (uvg (Sum.inr 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIp:∀ t:Ix,dot 4 (uvg (Sum.inr 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low8 high8 2 2 8 5 4 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIk
 ·exact uDIl
 ·exact uDIm
 ·exact uDIn
 ·exact uDIo
 ·exact uDIp
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def utZ:Ix->List BF64:=
 Sum.elim ![[elt 0x333787dc34310de0,elt 0xae94d45f53cbd53f,elt 0x6a4d5dae50fd1853,elt 0x6e9943614b2ae11e,elt 0xa3c2c721df7d2cc3,elt 0x9e51cb342e4de4c3,elt 0x297cba45b65490aa],[elt 0x9ff320b88da5b0f3,elt 0x841c3be7480d58d0,elt 0x44799037470f7510,elt 0x6b1676916c024339,elt 0x568b4cda2c988b03,elt 0xd28977f37185dd8,elt 0x1bf191fbbff44748],[elt 0x6bb3c7221b41925d,elt 0xa2598307bfe88994,elt 0xfa9b2740779a1905,elt 0x58ec8302fdc5c244,elt 0x6a5e993a4c0073ed,elt 0x7a9981239856c467,elt 0x774a04b9b51d0277]]
  ![[elt 0x30c81b69785aa9c4,elt 0xb347783e79e4a002,elt 0x4656118ef66eecf,elt 0x484b1634ccffb0bf,elt 0xba31fd609a7b6ddc,elt 0x49fc9d81373088fc,elt 0xd413234c0c60a3e6],[elt 0x18452e40b0ee8ca,elt 0x3e114903150ae9fb,elt 0xc247b92e5d0b094e,elt 0x5231852f0a1ce59d,elt 0x9ff6f74a08de880c,elt 0xfa96e074c04cc783,elt 0xba9a723b2d6f7a52],[elt 0x18a468f059b093ee,elt 0x8ea243c87a8f00a2,elt 0x2830807c7b25c52e,elt 0x6352cac6c11d2f7e,elt 0x5ba67bbe9b90e27a,elt 0xd1eb4b4f045ea0ca,elt 0x98da8f059519ce1d],[elt 0xb7687bf821a8fc69,elt 0x54318031ff68ccd7,elt 0x9f2316b4ae0f8e2d,elt 0x8eff4dd07000af5b,elt 0x82e685ca14ee1611,elt 0xbcba139c89de78de,elt 0x9a5aa864054901c7]]
private def uAa5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b]
private theorem uvY:labels 2 3 low9 high9 (Sum.inl 0)=uAa5:=by decide +kernel
private def uAa6:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542]
private theorem uvZ:labels 2 3 low9 high9 (Sum.inl 1)=uAa6:=by decide +kernel
private def uAa7:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64,elt 0xfb4125d2640a1059]
private theorem uva:labels 2 3 low9 high9 (Sum.inl 2)=uAa7:=by decide +kernel
private def uAa8:List BF64:=[elt 0xa9d885094f9a8f54,elt 0x3d898147ceffb898,elt 0xce46d3a95372dfb6,elt 0xb8adbb00db82d99,elt 0xd854c95832b611d8,elt 0xc7deffd745a398b9,elt 0x5ffb17f6e9e72aae,elt 0xc15786d36742a8ea,elt 0xc0f4538ce2404be,elt 0x54bbd143c49c34ed,elt 1]
private theorem uvb:labels 2 3 low9 high9 (Sum.inr 0)=uAa8:=by decide +kernel
private def uAa9:List BF64:=[0,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,elt 1]
private theorem uvc:labels 2 3 low9 high9 (Sum.inr 1)=uAa9:=by decide +kernel
private def uBgF:List BF64:=[0,0,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private theorem u6d:labels 2 3 low9 high9 (Sum.inr 2)=uBgF:=by decide +kernel
private def uBgG:List BF64:=[0,0,0,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private theorem u6e:labels 2 3 low9 high9 (Sum.inr 3)=uBgG:=by decide +kernel
private theorem uDIv:∀ t:Ix,dot 4 (utZ (Sum.inl 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIw:∀ t:Ix,dot 4 (utZ (Sum.inl 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIx:∀ t:Ix,dot 4 (utZ (Sum.inl 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIy:∀ t:Ix,dot 4 (utZ (Sum.inr 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIz:∀ t:Ix,dot 4 (utZ (Sum.inr 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDI0:∀ t:Ix,dot 4 (utZ (Sum.inr 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDI1:∀ t:Ix,dot 4 (utZ (Sum.inr 3)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low9 high9 2 3 7 6 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIv
 ·exact uDIw
 ·exact uDIx
 ·exact uDIy
 ·exact uDIz
 ·exact uDI0
 ·exact uDI1
end
section
local notation "Ix" => Fin 2 ⊕ Fin 4
private def w92:Ix->List BF64:=
 Sum.elim
  ![[elt 0x38da9197a90248e8,elt 0xc4f1220eb89d2984,elt 0xd8a0855f7423113a,elt 0xf2d03ef88b86723e,elt 0x44059242a74bc4ac,elt 0xa6ccc3617bee7f30],
    [elt 0xaeb1d9db3fc4bb0e,elt 0xa0df1dc23fa0ba62,elt 0xfeb4e3b21ca956ef,elt 0xa932923ad78d59e1,elt 0x64bc97b28b2cd772,elt 0x17d975983b3de70d]]
  ![[elt 0x8e1efc165d369148,elt 0x8ecb692b850fa937,elt 0x33244e951b1d3619,elt 0x2da0b7fe181835fe,elt 0x8900f70283c7f21a,elt 0xaf21acf764f55925],
    [elt 0xf9573dda89c63b4b,elt 0x5d22d8558ed4bcb6,elt 0x5b34d85cf79ec8c,elt 0x4055bc10b612c27,elt 0x9b245968cfa54160,elt 0xdcdf72ba933f3715],
    [elt 0x2c0414093f6596c1,elt 0x14fe9843936d38a7,elt 0x3cf366c1e0976b96,elt 0x911a5939d2e465a9,elt 0x933bfa1bd40e7188,elt 0xf230b1725f2ef6b3],
    [elt 0xbff0cfca2110cbaf,elt 0x1b694658a373314,elt 0x9a74464b22111e36,elt 0x36d15b614d4f9d7a,elt 0x38d824d9e39e7d06,elt 0xaa62d322f1f69f1a]]
private theorem w92_inv (i:Ix):∀ t:Ix,dot 5 (w92 i) (labels 1 3 low9 high9 t)=
  if i=t then 1 else 0:=by
 rintro (t|t)<;>rcases i with (i|i)<;>fin_cases i<;>fin_cases t<;>decide +kernel
theorem rank92 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 have m3:p.coeff 3=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 apply four_rank η low9 high9 1 3 8 5 5 11 f e0 (by omega) m3
  (by omega) (by omega) (by omega) (by decide) w92
 ·rintro (i|i)<;>fin_cases i<;>decide
 exact w92_inv
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def uAAZ:Ix->List BF64:=
 Sum.elim ![[elt 0xd85c23dca0c0b38b,elt 0x9980d943de705b8b,elt 0xf3e896aa299dba52,elt 0xf9a70085ec7b19c3,elt 0x1135c710aa49e62a],[elt 0xfdff3a9a04eee06a,elt 0xbac3e4d1309b3099,elt 0x23179f14895dcb80,elt 0xcaff5c7d065b644e,elt 0x9ecf7f99ca591988],[elt 0x85ff68aa31f0660,elt 0x247346513c722680,elt 0x7a647a336c09c104,elt 0x4b0b1bb37c6f8def,elt 0xfb9242c40bbcc82a]]
  ![[elt 0xda39522d10360939,elt 0xc5a13e5c6c58b069,elt 0x94a3c24ac95dac1f,elt 0x2407500bd8cf67fd,elt 0xc7eda673f27ce871],[elt 0xab34e302ab3f74b2,elt 0x82a7528b1357ecd5,elt 0xb7aea9b61da50a33,elt 0x936944644bbea3bb,elt 0x72feca09604cccdd]]
private def uBfw:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private theorem uAEI:labels 2 1 low7 high7 (Sum.inl 0)=uBfw:=by decide +kernel
private def uBfx:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private theorem uAEJ:labels 2 1 low7 high7 (Sum.inl 1)=uBfx:=by decide +kernel
private def uBfy:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private theorem uAEK:labels 2 1 low7 high7 (Sum.inl 2)=uBfy:=by decide +kernel
private def uBfz:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private theorem uAEL:labels 2 1 low7 high7 (Sum.inr 0)=uBfz:=by decide +kernel
private def uBf0:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private theorem uAEM:labels 2 1 low7 high7 (Sum.inr 1)=uBf0:=by decide +kernel
private theorem uDIf:∀ t:Ix,dot 4 (uAAZ (Sum.inl 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIg:∀ t:Ix,dot 4 (uAAZ (Sum.inl 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIh:∀ t:Ix,dot 4 (uAAZ (Sum.inl 2)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIi:∀ t:Ix,dot 4 (uAAZ (Sum.inr 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIj:∀ t:Ix,dot 4 (uAAZ (Sum.inr 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
theorem rank74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low7 high7 2 1 9 4 4 9 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) uAAZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIf
 ·exact uDIg
 ·exact uDIh
 ·exact uDIi
 ·exact uDIj
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def uAAa:Ix->List BF64:=
 Sum.elim ![[elt 0x5d8e87dc5b0ddb7b, elt 0x58894209f30c43b1, elt 0x359c3f9102c4a738, elt 0x92943a65c078bdb0, elt 0x1e479f59b1cdf679], [elt 0xd7130cb7aba36260, elt 0x2a664235e94e274b, elt 0xac2567dad8797e91, elt 0x4cc7778aea8acb86, elt 0x59c21930ae2dd160]]
  ![[elt 0x798fa451dcd9bfd2, elt 0x772795fa6a351c19, elt 0xbb61224f01eebd7e, elt 0xd35b050122076636, elt 0x70da51485b8c8fdf], [elt 0x209eefe8569af135, elt 0xfe2b22d7164cb5f1, elt 0x8ca86732baf5aed0, elt 0x525d4f0001470c1f, elt 0xda739a7997b291e3], [elt 0xaf9f481612f12156, elt 0x286a252d5a785cdc, elt 0xa90811cfd4e6fd39, elt 0x98020ca02960933e, elt 0xeb9a0a7b8f2a318d]]
private def uBgA:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0x60b3545d0fa0453e, elt 0x5b97c47763182a81, elt 0x57ae11b595aedc48, elt 0x89ac285eb45d26d2, elt 0xabe6d8e0784ce5e9, elt 0x2475e42db56f0e73, elt 0xe50fb9e2a4a1585f, elt 0x242a2b93ad08b51d]
private theorem uAEN:labels 1 2 low8 high8 (Sum.inl 0)=uBgA:=by decide +kernel
private def uBgB:List BF64:=[0, elt 0x7f18e9ba0b7646cb, elt 0x59f74ea3ff411621, elt 0xdc53f376baa0a924, elt 0xb9b4db8075f586dd, elt 0xebd0ef484a4da6f0, elt 0x83cdba216ed5fd42, elt 0xbff00d8b39d6481b, elt 0x28a0d2f91de47e6e, elt 0x59bb4300a09c0d78, elt 0x29e16aec2fa0da26]
private theorem uAEO:labels 1 2 low8 high8 (Sum.inl 1)=uBgB:=by decide +kernel
private def uBgC:List BF64:=[elt 0x144b5c30139c72cf, elt 0xba892c8281fe1791, elt 0x20399388855af087, elt 0x6618a4df3a24ef8e, elt 0x6e083eb69e0f641, elt 0x68c5efa377dbfcc1, elt 0x61d1281e41402fc7, elt 0xf84155a21e844293, elt 0x640fbac5859b3f72, elt 0x57240316b1bb3494, elt 0xfaa6f0e06e0ae43d, 1]
private theorem uAEP:labels 1 2 low8 high8 (Sum.inr 0)=uBgC:=by decide +kernel
private def uBgD:List BF64:=[0, elt 0x1bb4f7e6b9742755, elt 0xf1ab938f6a638137, elt 0x2c1160998e7186d5, elt 0xd89819d6f9e22c48, elt 0x159a480695640ab6, elt 0xcfd220e94e51fc6d, elt 0xcc1d7b1b6e954c12, elt 0x95f00abaa9ed28, elt 0x9da14644b4fe64b4, elt 0xefc628f505675bd7, elt 0x15fead9f53171910, 1]
private theorem uAEQ:labels 1 2 low8 high8 (Sum.inr 1)=uBgD:=by decide +kernel
private def uBgE:List BF64:=[0, 0, elt 0x58f0a3a702d50ccd, elt 0x1359beb49b70c253, elt 0x2b240e1b9c128cca, elt 0x388789c4198c7add, elt 0x5bbcc9bdb68444c8, elt 0x67547a6d39570ecb, elt 0x63245d7bd1e71cf2, elt 0x45429eed535102ec, elt 0x997df94ea5cdf4fa, elt 0x1b1165c97b8257ff, elt 0xba9010faa2cdd07, 1]
private theorem uAER:labels 1 2 low8 high8 (Sum.inr 2)=uBgE:=by decide +kernel
private theorem uDIq:∀ t:Ix,dot 5 (uAAa (Sum.inl 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIr:∀ t:Ix,dot 5 (uAAa (Sum.inl 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIs:∀ t:Ix,dot 5 (uAAa (Sum.inr 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIt:∀ t:Ix,dot 5 (uAAa (Sum.inr 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIu:∀ t:Ix,dot 5 (uAAa (Sum.inr 2)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
theorem rank84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low8 high8 1 2 9 4 5 10 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) uAAa
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIq
 ·exact uDIr
 ·exact uDIs
 ·exact uDIt
 ·exact uDIu
end
end utN
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
section UnitMinor67
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]
def det67 (a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)
theorem uBlO {a b c d f g:F[X]} {m:ℕ}
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dc:c.natDegree<=m)
 (dd:d.natDegree<=m) (df:f.natDegree<=m) (dg:g.natDegree<=m):
 (det67 a b c d f g).natDegree<=4*m:=by
 have pair {w x y z:F[X]} (dw:w.natDegree<=m) (dx:x.natDegree<=m)
   (dy:y.natDegree<=m) (dz:z.natDegree<=m):(w*x-y*z).natDegree<=m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply (natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (pair da df db dd)
    (pair db dg dc df)) (by omega)))
 rw[natDegree_pow]
 have:=pair da dg dc dd
 omega
theorem uAvo {a b c p e:F[X]} (cp:IsCoprime e p)
 (hp:246<=p.natDegree) (db:b.natDegree<=22) (dc:c.natDegree<=22)
 (nz:a≠0\/b≠0\/c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro eq
 have h (x:F[X]) (dx:x.natDegree<=22) (w:p∣x):x=0:=by
  by_contra nzx
  have:=natDegree_le_of_dvd w nzx
  omega
 have zc:c=0:=h _ dc ((show IsCoprime p (e^2) from cp.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination eq⟩)
 rw[zc,zero_mul,add_zero] at eq
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have small:a*p+b*e=0:=by
  apply mul_left_cancel₀ pn
  linear_combination eq
 have zb:b=0:=h _ db (cp.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination small⟩)
 rw[zb,zero_mul,add_zero] at small
 have za:=(mul_eq_zero.mp small).resolve_right pn
 exact nz.elim (· za) (fun u=>u.elim (· zb) (· zc))
theorem uBlQ {a b c d f g h p e:F[X]} (cp:IsCoprime e p) (en:e≠0)
 (hp:246<=p.natDegree) (dp:p.natDegree<=269) (de:e.natDegree<=269) (dh:h.natDegree=512)
 (da:a.natDegree<=22) (db:b.natDegree<=22) (dc:c.natDegree<=22)
 (dd:d.natDegree<=22) (df:f.natDegree<=22) (dg:g.natDegree<=22)
 (nz:a≠0\/b≠0\/c≠0)
 (eq:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 det67 a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2
 have live:A≠0:=uAvo cp hp db dc nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have gap {u v:F[X]} (dv:v.natDegree<512) (we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un hn
  rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d
  omega
 by_cases az:a=0
 ·have lowB:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have sz:=natDegree_mul live hn
  unfold A at sz
  rw[eq_neg_of_add_eq_zero_left eq,natDegree_neg] at sz
  have bz:b=0:=by
   by_contra bn
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
   rw[az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only [A,az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using live)) en] at sz
   have d1:=natDegree_mul bn pn
   have d2:(c*e).natDegree<=c.natDegree+e.natDegree:=natDegree_mul_le
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at sz
   omega
  have cn: c≠0:=(nz.resolve_left (not_not.mpr az)).resolve_left (not_not.mpr bz)
  have dn:d≠0:=by
   intro dz
   have short:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ en
    rw[az,dz] at eq
    linear_combination eq
   have gv:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> omega
   have zw:=gap gv short
   rw[bz,zero_mul,zero_add] at zw
   exact (mul_ne_zero cn en) zw
  simp [det67,az,bz,cn,dn]
 have large:512<=(a*h+d).natDegree:=by
  have dg':=natDegree_mul az hn
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d
 let Q:=a*g-c*d
 have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A
  linear_combination a*eq
 intro zero
 have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A
  unfold det67 at zero
  linear_combination a*e^2*zero
 have nzp:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero
   simpa only [z,zero_mul,sub_zero] using zero
  have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
  have nz:=mul_ne_zero (neg_ne_zero.mpr ne) live
  rw[<-rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
  exact nz rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have link:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ live
  change P^2*e*A= -(a*h+d)*u*A
  linear_combination e*fac+u*rel
 have degp:P.natDegree<=44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
 have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
 rw[<-link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitMinor67
section UnitRise67
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open scoped Classical
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
variable {l y:F[X]} (s:Shape l y)
private theorem keep67 {n r v:F[X]} (hv:uok s v)
 (hi:n.natDegree+8<=r.natDegree)
 (mod:r.natDegree%64=8 \/ r.natDegree%64=40 \/ r.natDegree%64=48):
 n.natDegree+8<=(r+v).natDegree:=by
 have hv0:=hv.rest
 have ne:r.natDegree≠v.natDegree:=by omega
 rw[dom67 ne]
 exact hi.trans (le_max_left _ _)
private theorem uDbH {n a b c v:F[X]} (hv:uok s v)
 (eq:n=a*s.t+b*l+c) (da:a≠0->a.natDegree+64<=n.natDegree)
 (db:b≠0->b.natDegree+64<=n.natDegree) (dc:c.natDegree=n.natDegree)
 (hc:Block c) (nc:c≠0):n.natDegree+8<=(y*n+v).natDegree:=by
 have al:(a*s.t).natDegree+32<=n.natDegree \/ a*s.t=0:=by
  by_cases z:a=0
  ·right;simp [z]
  left;have:=(show (a*s.t).natDegree<=a.natDegree+s.t.natDegree from natDegree_mul_le)
  have:=s.dt
  specialize da z
  omega
 have bl:(b*l).natDegree+32<=n.natDegree \/ b*l=0:=by
  by_cases z:b=0
  ·right;simp [z]
  left;have:=(show (b*l).natDegree<=b.natDegree+l.natDegree from natDegree_mul_le)
  have:=s.dl
  specialize db z
  omega
 have nl:(y*(a*s.t+b*l)).natDegree<=n.natDegree:=by
  by_cases z:a*s.t=0/\b*l=0
  ·simp [z.1,z.2]
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add le_rfl (natDegree_add_le _ _)).trans
  rw[s.dy]
  rcases al with aa|aa <;> rcases bl with bb|bb
  ·omega
  ·rw[bb,natDegree_zero];omega
  ·rw[aa,natDegree_zero];omega
  exact (z ⟨aa,bb⟩).elim
 have zn:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 let r:=s.z*c+y*(a*s.t+b*l)
 have dr:r.natDegree=n.natDegree+8:=by
  have d:(s.z*c).natDegree=n.natDegree+8:=by rw[natDegree_mul zn nc,s.dz,dc,add_comm]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans d
 let u:=C s.δ*c*s.t+C s.γ*c*l+0
 have cut:uok s u:=⟨_,_,_,hc.sc _,hc.sc _,⟨0,by simp⟩,rfl⟩
 rw[show y*n+v=r+(v+u) by unfold r u;rw[eq];simp only[s.high];ring]
 have cd:=hc.deg
 exact keep67 s (hv.plus cut) dr.ge (by omega)
private theorem uCXQ {n a b c v:F[X]} (hv:uok s v)
 (eq:n=a*s.t+b*l+c) (da:a.natDegree<=b.natDegree)
 (dc:c.natDegree<=b.natDegree) (db:n.natDegree=b.natDegree+32)
 (ha:Block a) (hb:Block b) (nb:b≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 let m:=C s.δ*b+C s.γ*a
 let r:=m*l*s.t+s.z*b*l
 let q:=(C s.δ*s.t+s.z)*a*s.t+y*c
 have nz:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 have nt:s.t≠0:=by intro z;have d:=s.dt;rw[z,natDegree_zero] at d;omega
 have nl:l≠0:=by intro z;have d:=s.dl;rw[z,natDegree_zero] at d;omega
 have mb:Block m:=(hb.sc _).add (ha.sc _)
 have b0:=hb.deg
 have dr:n.natDegree+8<=r.natDegree /\ (r.natDegree%64=40 \/ r.natDegree%64=48):=by
  have dz:(s.z*b*l).natDegree=b.natDegree+40:=by
   rw[natDegree_mul (mul_ne_zero nz nb) nl,natDegree_mul nz nb,s.dz,s.dl];omega
  unfold r
  by_cases mz:m=0
  ·rw[mz,zero_mul,zero_mul,zero_add,dz];omega
  have md:(m*l*s.t).natDegree=m.natDegree+48:=by
   rw[natDegree_mul (mul_ne_zero mz nl) nt,natDegree_mul mz nl,s.dl,s.dt]
  have:=mb.deg
  rw[dom67 (p:=m*l*s.t) (q:=s.z*b*l) (by omega)]
  omega
 have dq:q.natDegree<=n.natDegree:=by
  have d:(C s.δ*s.t+s.z).natDegree<=16:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans s.dt.le) (s.dz.trans_le (by decide)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[s.dt];omega
  apply natDegree_mul_le.trans
  rw[s.dy];omega
 have eq':y*n+v=r+q+(v+C s.γ*b*l^2):=by unfold r m q;rw[eq];simp only[s.high];ring
 rw[eq']
 have dv:=hv.plus (uAp0 s (hb.sc s.γ))
 have hq:(r+q).natDegree=r.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by omega)
 exact keep67 s dv (by rw[hq];exact dr.1) (by rw[hq];exact .inr dr.2)
theorem rise67 {n v:F[X]} (hn:uok s n) (hv:uok s v) (nn:n≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 obtain ⟨a,b,c,ha,hb,hc,eq⟩:=hn
 obtain ⟨da,db,dc,dn⟩:=u4i s ha hb hc
 rw[<-eq] at da db dc dn
 have a0:=ha.deg
 have b0:=hb.deg
 have c0:=hc.deg
 have lt (h:n.natDegree%64=0) :
   (a≠0->a.natDegree+64<=n.natDegree) /\ (b≠0->b.natDegree+64<=n.natDegree):=by
  exact ⟨fun na=>by specialize da na;omega,fun nb=>by specialize db nb;omega⟩
 have top (h:n.natDegree≠0):n.natDegree<=max (max (if a=0 then 0 else a.natDegree+16)
   (if b=0 then 0 else b.natDegree+32)) c.natDegree:=by
  rw[eq]
  apply (natDegree_add_le _ _).trans
  apply max_le_max _ le_rfl
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·split
   ·rename_i he; simp[he]
   rw[<-s.dt];exact natDegree_mul_le
  split
  ·rename_i he; simp[he]
  rw[<-s.dl];exact natDegree_mul_le
 rcases dn with dz|dz|dz
 ·obtain ⟨ca,cb⟩:=lt dz
  have both:c.natDegree=n.natDegree /\ c≠0:=by
   by_cases sm:n.natDegree=0
   ·have az:a=0:=by by_contra nz;specialize ca nz;omega
    have bz:b=0:=by by_contra nz;specialize cb nz;omega
    simp only[az,bz,zero_mul,zero_add] at eq
    exact eq ▸ ⟨rfl,nn⟩
   have u:=top sm
   have outside:(if a=0 then 0 else a.natDegree+16)<n.natDegree:=by
    split
    ·omega
    ·specialize ca (by assumption);omega
   have inside:(if b=0 then 0 else b.natDegree+32)<n.natDegree:=by
    split
    ·omega
    ·specialize cb (by assumption);omega
   exact ⟨by omega,by intro z;rw[z,natDegree_zero] at dc u;omega⟩
  exact uDbH s hv eq ca cb both.1 hc both.2
 ·have yn:y≠0:=by intro z;have d:=s.dy;rw[z,natDegree_zero] at d;omega
  have d:n.natDegree+32=(y*n).natDegree:=by rw[natDegree_mul yn nn,s.dy,add_comm]
  exact keep67 s hv (by omega) (by omega)
 have t:=top (by omega)
 have aa:a.natDegree+16<n.natDegree:=by
  by_cases az:a=0
  ·rw[az,natDegree_zero];omega
  specialize da az;omega
 have nb:b≠0:=by
  intro z
  rw[if_pos z] at t
  split at t <;> omega
 have same:n.natDegree=b.natDegree+32:=by
  rw[if_neg nb] at t
  specialize db nb
  split at t <;> omega
 exact uCXQ s hv eq (by omega) (by omega) same ha hb nb
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitRise67
section UnitSqueeze67
section EarlierProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0->b.eval x=0->c.eval x=0->d.eval x=0->f.eval x=0->g.eval x=0->False
private theorem uBT8 {a b c d f g l:F[X]} {x:F}
 (u:(a^64*l^2+b^64*l+c^64).eval x=0)
 (v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
 have dt:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have grab {A B C₀:F[X]} (h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only [eval_add,eval_mul,eval_pow,<-dt] at h
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  linear_combination h
 have ax:=grab u
 have dx:=grab v
 let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have left:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P
  linear_combination a.eval x*dx-d.eval x*ax
 have right:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P
  linear_combination b.eval x*dx-f.eval x*ax
 simp only[det67,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring
theorem uCNf [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dc:c.natDegree<=m)
 (dd:d.natDegree<=m) (df:f.natDegree<=m) (dg:g.natDegree<=m)
 (dn:det67 a b c d f g≠0) (prim:Prim67 a b c d f g)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l^2+b^64*l+c^64) (inT:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x<=2) /\ M.natDegree<=8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=2:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf,zg⟩:=flat67 (dl x) (dvd_trans dv inT)
  exact prim x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have sub:M∣(det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero dn dn)]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=uBT8 (vanish inN) (vanish inT)
   have pd:=(rootMultiplicity_pos dn).mpr (show (det67 a b c d f g).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 dn)
 rw[natDegree_pow] at size
 have:=uBlO da db dc dd df dg
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem u5Z {p e a b c:F[X]} (hp:246<=p.natDegree) (en:e≠0)
 (gap:e.natDegree+8<=p.natDegree) (sz:(a*p^2+b*p*e+c*e^2).natDegree<=48)
 (db:b.natDegree<=6) (dc:c.natDegree<=6):a=0 /\ b=0:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have cg:(c*e^2).natDegree<=c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have az:a=0:=by
  by_contra an
  have atp:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at atp
  have bt:(b*p*e).natDegree<=b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have lt:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt lt] at sz
  omega
 refine ⟨az,?_⟩
 by_contra bn
 have bt:=natDegree_mul (mul_ne_zero bn pn) en
 rw[natDegree_mul bn pn] at bt
 rw[az,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sz
 omega
theorem uDdp [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=512) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (top:246<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=269) (de:e.natDegree<=269)
 (da:a.natDegree<=22) (db:b.natDegree<=22) (dc:c.natDegree<=22)
 (dd:d.natDegree<=22) (df:f.natDegree<=22) (dg:g.natDegree<=22)
 (nz:a≠0\/b≠0\/c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0 /\ b=0 /\ 246<=p.natDegree /\ d.natDegree<=6 /\ f.natDegree<=6 /\ g.natDegree<=6 /\
 ∃M:F[X],M≠0 /\ c^64=e*M /\ ∀x:F,M.rootMultiplicity x<=2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain ⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain ⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have nn:N≠0:=by intro z;obtain ⟨r,u,v⟩:=eq z;exact nz.elim (· r) (fun h=>h.elim (· u) (· v))
 have grow:N.natDegree+8<=(y*N+T).natDegree:=rise67 s ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8<=p.natDegree:=by omega
 have hp:246<=p.natDegree:=by omega
 have live:=uBlQ cp en hp dp de dh da db dc dd df dg nz low
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨cap,bound⟩:=uCNf (m:=m) (M:=M) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) live prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree<=269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add de bound)
 have td:T.natDegree<=301+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m<=6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree<=269+8*m at nd
  change (d^64*l^2+f^64*l+g^64).natDegree<=301+8*m at td
  have r:64*m<=365+8*m:=by clear * - an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sd:=natDegree_mul (uAvo cp hp db dc nz) hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at sd
 have boundB:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain ⟨za,zb⟩:=u5Z (a:=a) (b:=b) (c:=c) hp en gap (by omega) (by omega) (by omega)
 refine ⟨za,zb,hp,by omega,by omega,by omega,M,mn,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitSqueeze67
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
theorem uDGo (x y:R)
  (rx:Red F x y 64 5 (x^64)) (ry:Red F x y 121 5 (y^8))
  (gen:∀M:Submodule F R,(∀i:ℕ,x^i∈M)->⊤<=M)
  (sz:64*8=Module.finrank F R):LinearIndependent F (xy x y 64 8):=by
 let V:=Submodule.span F (Set.range (xy x y 64 8))
 have aux (n:ℕ) (i j:ℕ) (eq:2*i+31*j=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
   by_cases u:64<= i
   ·obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=rx (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_assoc]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[<-mul_assoc,<-pow_add]
     apply ih _ _ _ _ rfl
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,<-pow_add]
     apply ih _ _ _ _ rfl
     omega
   by_cases v:8<=j
   ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=ry (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_left_comm]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[<-mul_assoc,<-pow_add]
     apply ih _ _ _ _ rfl
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,<-pow_add]
     apply ih _ _ _ _ rfl
     omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 ·apply gen
  intro i
  simpa using aux _ i 0 rfl
 ·simpa using sz
section
variable [CharP R 2] (η:BF64 →+* F)
private theorem short (M:Submodule F R) (y:R) (hy:∀i:ℕ,i<5->(i=3->False)->y^i∈M)
  (cs:List BF64) (i:ℕ) (h:i+cs.length<=3):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw[List.length_cons] at h
  rw[leval,<-pow_mul,<-pow_succ]
  refine M.add_mem ?_ (ih _ (by omega))
  have lt:2^i<5:=by
   have g:2^i<=(2:ℕ)^2:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (hy _ lt (by have ii:i<=2:=by omega
                                                                                       interval_cases i <;> decide))
theorem narrow {hs:List BF64} (cert:Certificate 6 3 hs)
  (x:R) (α:F) (xp:x^(2^(6+3))=algebraMap F R α) :
  let y:=leval ((algebraMap F R).comp η) hs x
  (∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<5->(j=3->False)->y^j∈M)-> (x^(2^6))∈M)/\(∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<5->(j=3->False)->y^j∈M)-> (y^(2^3))∈M):=by
 intro y
 have step (M:Submodule F R) (hx:∀i:ℕ,i<2^6->x^i∈M) (hy:∀j:ℕ,j<5->(j=3->False)->y^j∈M)
   (q cs:List BF64) (cl:cs.length<=3) (cc:clean 6 (6+3) 0 (plus q (mix cs hs))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have high (i:ℕ) (hi:6+3<= i):x^(2^i)∈M:=by
   obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw[pow_add,pow_mul,xp,<-map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=small_val η M x hx high _ 0 cc
  have u:=short η M y hy cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,lplus,mix_val] at v u
  simpa only [y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.cl cert.cu
  simpa [lshift,leval] using w
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.dl cert.du
  simpa only [lshift,y] using w
end
variable [CharP F 2]
private theorem evalspan (q:F[X]) (M:Submodule F (AdjoinRoot q)) (t:F[X]) (k:ℕ)
 (hk:t.natDegree<k) (hx:∀i:ℕ,i<k->(AdjoinRoot.root q)^i∈M):
 AdjoinRoot.mk q t∈M:=by
 rw[as_sum_range_C_mul_X_pow t,map_sum]
 apply M.sum_mem
 intro i hi
 rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
 have lt:=Finset.mem_range.mp hi
 simpa only[Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (t.coeff i) (hx i (by omega))
theorem uBUz [CharP F 2] (η:BF64 →+* F)  {hs:List BF64}
  (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree<=15) (α:F):
  let q: F[X]:=(Polynomial.X-C α)^(2^(6+3))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η hs+T)) (2^6) (2^3)):=by
 intro q
 have deg:q.natDegree=2^(6+3):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have hq:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[deg] at v
  exact (by positivity:0<(2:ℕ)^(6+3)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective hq) 2
 have xp:(AdjoinRoot.root q)^(2^(6+3))=algebraMap F (AdjoinRoot q) (α^(2^(6+3))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(6+3)))=0 at u
  rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw[map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η hs)=leval ((algebraMap F (AdjoinRoot q)).comp η) hs (AdjoinRoot.root q):=by
  rw[<-AdjoinRoot.aeval_eq,aeval_def,u0T]
 have s:=narrow η cert _ _ xp
 rw[<-eq] at s
 let x:=AdjoinRoot.root q
 let y:=AdjoinRoot.mk q (linear η hs)
 let u:=AdjoinRoot.mk q T
 have pow (M:Submodule F (AdjoinRoot q)) (hx:∀i:ℕ,i<64->x^i∈M)
   (hy:∀i:ℕ,i<5->(y+u)^i∈M):
   ∀i:ℕ,i<5-> (i=3 -> False) -> y^i∈M:=by
  have ps (r:ℕ) (hr:2^r<=4):y^(2^r)∈M:=by
   have a:=hy (2^r) (by omega)
   rw[add_pow_char_pow _ _ 2] at a
   have b:u^(2^r)∈M:=by
    unfold u;rw[<-map_pow]
    apply evalspan q M _ 64 _ hx
    rw[natDegree_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul hr ht) (by decide)
   simpa using M.sub_mem a b
  intro i hi ne
  have ni:i≠3:=ne
  have d:i=0 \/ i=1 \/ i=2 \/ i=4:=by omega
  rcases d with rfl|rfl|rfl|rfl
  ·simpa using hy 0 (by decide)
  ·exact ps 0 (by decide)
  ·exact ps 1 (by decide)
  ·exact ps 2 (by decide)
 rw[map_add]
 apply uDGo
 ·intro M hx hy
  apply s.1 M hx
  exact pow M hx hy
 ·intro M hx hy
  change (y+u)^(2^3)∈M
  rw[add_pow_char_pow _ _ 2]
  have xx:∀i:ℕ,i<64->x^i∈M:=fun i hi=>hx i (by omega)
  refine M.add_mem (s.2 M xx (pow M xx hy)) ?_
  unfold u;rw[<-map_pow]
  apply evalspan q M _ 121 _ hx
  rw[natDegree_pow]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (by decide)
 ·intro M gen u _
  obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw[as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 ·have qn:q≠0:=by intro z;rw[z,natDegree_zero] at deg;exact (by positivity:0<(2:ℕ)^(6+3)).ne deg
  rw[(AdjoinRoot.powerBasis qn).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add];decide
theorem uCOF [CharP F 2] (η:BF64 →+* F)  {a b:ℕ} (ha:a=6) (hb:b=3) {hs:List BF64}
  (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree<=15) {e:F[X]} (ep:0<e.natDegree)
  (c:Fin (2^a) × Fin (2^b) -> F)
  (dv:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have dp:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h
  omega
 obtain ⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) dp
 let q: L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ: F[X]→+*L[X]:=mapRingHom σ
 let ψ: L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have d':q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ dv)
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr d'
 have hh:φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp[φ]
  rw[cm]
  simp[φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) hs+T.map σ)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only[Algebra.smul_def,map_mul,map_pow,map_add,hh]
  simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 subst a b
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (uBUz (σ.comp η) cert (T.map σ) (by rw[natDegree_map];exact ht) α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
variable {S:Source F} {D:ℕ} {l p:F[X]}
theorem offsetCut (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (ha:a=6) (hb:b=3) (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree<=15)
  (f:Frame S (2^(a+b)) D (linear η hs) l p)
  (hd:(linear η hs+T).natDegree=D) (ep:0<S.e.natDegree) (m k c n r M:ℕ)
  (em:2^b=m+1) (ek:2^a=k+1) (e0:Packed S 1 0 c 1) (e1:Packed S 1 0 c (linear η hs+T))
  (pos:0<r) (low:r<=2^(a+b)) (high:k+m*D+n*S.U.natDegree<(M+1)*r)
  (count:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Cut S M:=by
 let h:=linear η hs+T
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a) × Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1) × I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S m (n*S.ℓ) (m*c+k) (R z):=by
  have d1:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  have p1:Packed S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel d2] at u
   exact u
  have p2:Packed S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact (p1.shift z.2.1.val).raise (Nat.add_le_add_left d1 _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=k+m*D+n*S.U.natDegree:=by
  have d1:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add d1 (Nat.mul_le_mul_right D d2)
  ·rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (w:Fin (n+1) × I->F) (ne:w≠0) :(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have red (j:Fin (n+1)) (e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw[f.len] at e
   exact uCOF η ha hb cert T ht ep (fun i=>w (j,i)) e
  have pass (j) (d:v∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=layers (pow_ne_zero S.ℓ f.en) f.redU.symm n W pass u
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using count
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m (n*S.ℓ) (m*c+k) r _ pk top inj (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
private theorem clearLead {e v:F[X]} (en:e≠0) (b:ℕ) (le:v.natDegree<=e.natDegree+b+1):
 ∃z:F,(v+C z*(Polynomial.X^(b+1)*e)).natDegree<=e.natDegree+b:=by
 let q:=Polynomial.X^(b+1)*e
 have dq:q.natDegree=e.natDegree+b+1:=by
  unfold q;rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow];omega
 let z:= -v.coeff (e.natDegree+b+1)/q.leadingCoeff
 refine ⟨z,?_⟩
 change (v+C z*q).natDegree<=_
 have ub:(v+C z*q).natDegree<=e.natDegree+b+1:=
  (natDegree_add_le _ _).trans (max_le le ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(v+C z*q).natDegree=e.natDegree+b+1:=by omega
 have n:v+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(v+C z*q).coeff (v+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (e.natDegree+b+1)=q.leadingCoeff by rw[<-dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]
private def form (a b c:F):F[X]:=C a*Polynomial.X^4+C b*Polynomial.X^2+C c*Polynomial.X
private theorem fdeg (a b c:F):(form a b c).natDegree<=4:=by
 unfold form
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
 all_goals apply (natDegree_C_mul_le _ _).trans;simp
private theorem feval (a b c:F) (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R):
 (form a b c).eval₂ σ (x+y)=(form a b c).eval₂ σ x+(form a b c).eval₂ σ y:=by
 simp only [form,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
 rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow _ _ 2,add_pow_char _ _ 2]
 ring
private theorem fee (a b c:F) (k:ℕ) (hk:k=0\/k=4\/k=8):
 ∃ Q:F[X][X],Q.natDegree<=k /\
  ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
    (Polynomial.X^k*form a b c).eval₂ σ (x+y)=(Polynomial.X^k*form a b c).eval₂ σ x+see σ x y Q:=by
 rcases hk with rfl|hk
 ·refine ⟨C (form a b c),by rw[natDegree_C],?_⟩
  intro R _ _ σ x y
  rw[pow_zero,one_mul,see_eval,feval]
 let L:=form a b c
 refine ⟨Polynomial.X^k*C L + C (Polynomial.X^k)*here L + C (Polynomial.X^k*L),?_,?_⟩
 ·refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  ·exact natDegree_mul_le.trans (by rw[natDegree_X_pow,natDegree_C,add_zero])
  ·apply (natDegree_C_mul_le _ _).trans
   exact (here_deg L).trans ((fdeg _ _ _).trans (by omega))
  ·rw[natDegree_C];omega
 intro R _ _ σ x y
 obtain ⟨i,hi⟩:∃i:ℕ,k=2^i:=by rcases hk with rfl|rfl;exact ⟨2,rfl⟩;exact ⟨3,rfl⟩
 unfold L
 simp only [map_pow,map_add,map_mul,see_X,see_eval,see_here,eval₂_mul,eval₂_pow,eval₂_X]
 rw[hi,add_pow_char_pow _ _ 2,feval]
 ring
theorem split (f:Frame S 512 4096 Hi Lo p)
 (k:ℕ) (hk:k=0\/k=4\/k=8) (dp:p.natDegree=S.e.natDegree+k+4) :
 (∃z:F,(p+C z*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3) \/
 (∃T:F[X],T.natDegree<=15 /\ Packed S 1 0 (S.e.natDegree+k) (Hi+T)):=by
 obtain ⟨a,ha⟩:=clearLead (v:=p) f.en (k+3) (by omega)
 by_cases h:(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3
 ·exact .inl ⟨a,h⟩
 right
 have ha':(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree<=S.e.natDegree+k+2:=by
  change (p+C a*(Polynomial.X^(k+4)*S.e)).natDegree<=S.e.natDegree+(k+3) at ha
  omega
 obtain ⟨b,hb⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)) f.en (k+1) (by omega)
 obtain ⟨c,hc⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)) f.en k (by omega)
 let T:=Polynomial.X^k*form a b c
 have dc:(p+T*S.e).natDegree<=S.e.natDegree+k:=by
  rw[show p+T*S.e=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)+C c*(Polynomial.X^(k+1)*S.e) by unfold T form;rw[pow_add,pow_add,pow_add];ring]
  exact hc
 obtain ⟨Q,dq,hq⟩:=fee a b c k hk
 let h:=Hi
 refine ⟨T,?_,here S.e*(C h+Q)+here (p+T*S.e),?_,?_⟩
 ·apply natDegree_mul_le.trans
  rw[natDegree_X_pow]
  have:=fdeg a b c
  omega
 ·refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add (here_deg _) ?_)) ((here_deg _).trans dc))
  exact (natDegree_add_le _ _).trans (max_le (by rw[natDegree_C];omega) dq)
 intro R _ _ σ x y nil hJ hU he
 rw[f.ej,eval₂_add,eval₂_mul] at hJ
 simp only [pow_one,pow_zero,one_mul,map_add,map_mul,see_here,see_eval,eval₂_add,eval₂_mul]
 change S.e.eval₂ σ x*((Hi).eval₂ σ (x+y)+T.eval₂ σ (x+y))=_
 have qt:T.eval₂ σ (x+y)=T.eval₂ σ x+see σ x y Q:=hq R σ x y
 rw[f.high R σ x y,qt]
 unfold h
 linear_combination hJ - (p.eval₂ σ x)*CharTwo.two_eq_zero (R:=R)
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
local notation "xx" => (Polynomial.X:F[X])
private theorem highD : (Hi).natDegree=4096:=
 udv η high7 12 (by decide) (by decide +kernel)
private theorem gap : (Hi-xx^4096).natDegree<=2048:=by
 have le:(Hi-xx^4096).natDegree<=4096:=
  (natDegree_sub_le _ _).trans (max_le (highD η).le (by rw[natDegree_X_pow]))
 by_contra! h
 have hn:Hi-xx^4096≠0:=by intro a;rw[a,natDegree_zero] at h;omega
 have nz:(Hi-xx^4096).coeff (Hi-xx^4096).natDegree≠0:=leadingCoeff_ne_zero.mpr hn
 generalize (Hi-xx^4096).natDegree=n at nz le h
 by_cases eq:n=4096
 ·subst n
  apply nz
  rw[coeff_sub,coeff_X_pow_self,show (4096:ℕ)=2^12 by decide,uek,
   show atIndex high7 12=1 by decide +kernel,map_one,sub_self]
 rw[coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at nz
 obtain ⟨j,rfl⟩:=usv η high7 n nz
 by_cases a:j<=11
 ·have b:2^j<=2048:=Nat.pow_le_pow_right (by decide:0<2) a
  omega
 have b:4096<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 12<=j by omega)
 omega
private theorem residual (n:ℕ):
 ((Hi)^(n+1)-xx^(4096*(n+1))).natDegree<=4096*n+2048:=by
 induction n with
 | zero=>simpa using gap η
 | succ n ih=>
  let u:=Hi
  rw[show (Hi)^(n+1+1)-xx^(4096*(n+1+1))=
        ((Hi)^(n+1)-xx^(4096*(n+1)))*Hi+xx^(4096*(n+1))*(Hi-xx^4096) by
          rw[pow_succ (Hi) (n+1),Nat.mul_succ 4096 (n+1),pow_add]; ring]
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[highD η];omega
  ·rw[natDegree_X_pow]
   have:=gap η
   omega
private theorem edgeD (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3):
 (S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))).natDegree=
    1024*S.e.natDegree+(4096*n+3072):=by
 let b:=p+C a*(xx^(4*(n+1))*S.e)
 let r:=(Hi)^(n+1)-xx^(4096*(n+1))
 let w:=(Lo)^2-C (a^1024)*r
 have hlow:(Lo).natDegree<=256:=ujC η low7 8 (by decide)
 have hw:w.natDegree<=4096*n+2048:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans (residual η n))
 have eq:S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))=b^1024+(S.e^512)^2*w:=by
  unfold b w r
  rw[f.eu,f.len,add_pow_char _ _ 2,show (1024:ℕ)=2^10 by decide,
     add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow,<-map_pow,<-pow_mul,<-pow_mul]
  rw[<-pow_mul xx,show 4*(n+1)*2^10=4096*(n+1) by omega]
  rw[map_neg]
  rw[show (512:ℕ)*2=2^10 by decide]
  ring_nf;rw[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero]
 rw[eq,natDegree_add_eq_left_of_natDegree_lt]
 ·unfold b;rw[natDegree_pow,e];omega
 ·apply lt_of_le_of_lt natDegree_mul_le
  unfold b
  rw[natDegree_pow,natDegree_pow,natDegree_pow,e]
  omega
private theorem highPack {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree<=c):
 Packed S 1 0 c 1 /\ Packed S 1 0 c Hi:=by
 let h:=Hi
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
private theorem axisHi {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree<=c):Axis S 1 0 c 0 4096:=by
 obtain ⟨a,b⟩:=highPack η f cc
 have d:=highD η
 exact ⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
theorem edgeAxis (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3)
 (c:ℕ) (cc:max S.e.natDegree p.natDegree<=c):
 Axis S (n+1) (2*512) ((n+1)*c) (1024*S.e.natDegree) (4096*n+3072):=by
 obtain ⟨l,h⟩:=highPack η f cc
 obtain ⟨_,_,u,w⟩:=f.pack le_rfl
 rw[f.len] at u w
 have hi:=h.pow (n+1)
 have lo:=l.pow (n+1)
 simp only[mul_zero,one_pow,mul_one] at hi lo
 have ep:=(w.pow 2).mul lo
 have up:=(u.pow 2).mul lo
 have hp:=(w.pow 2).mul hi
 simp only[mul_zero,mul_one,zero_add,add_zero] at ep up hp
 have top:=up.add (hp.scale (-(a^1024)))
 have deg:=edgeD η f n a e
 refine ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),?_,ep⟩,⟨_,?_,deg,top⟩⟩
 ·rw[natDegree_pow,natDegree_pow];omega
 ·intro he
  rw[he,natDegree_zero] at deg
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
private structure Tri where
 a : BF64
 b : BF64
 c : BF64
 deriving DecidableEq
private structure Row where
 a : BF64
 b : BF64
 c : BF64
 d : BF64
 e : BF64
 f : BF64
 g : BF64
 deriving DecidableEq
private def val3 (q:Tri) (x y:F):F:=η q.a+η q.b*x+η q.c*y
private def val7 (q:Row) (x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem squaring (x:BF64) (n:ℕ):FastBF64.fastPow2 x n=x^(2^n):=
 FastBF64.fastPow2_eq x n
private theorem powSix (x:BF64):FastBF64.fastPow2 x 6=x^64:=squaring x 6
private theorem powSeven (x:BF64):FastBF64.fastPow2 x 7=x^128:=squaring x 7
private def step (n:BF64) (a b:Tri):Row:=
 ⟨n,FastBF64.fastPow2 a.a 6,FastBF64.fastPow2 b.a 7,FastBF64.fastPow2 a.b 6,FastBF64.fastPow2 a.c 6,FastBF64.fastPow2 b.c 7,FastBF64.fastPow2 b.b 7+FastBF64.fastPow2 a.c 6⟩
private def plus7 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def sc7 (a:BF64) (q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri) (d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem add7 (p q:Row) (x y:F):
 val7 η (plus7 p q) x y=val7 η p x y+val7 η q x y:=by
 simp only[val7,plus7,map_add];ring
private theorem mul7 (a:BF64) (q:Row) (x y:F):
 val7 η (sc7 a q) x y=η a*val7 η q x y:=by
 simp only[val7,sc7,map_mul];ring
private theorem link (n:BF64) (a b:Tri) (x y:F):
 η n+x*(val3 η a x y)^64+y*(val3 η b x y)^128=val7 η (step n a b) x y:=by
 have pow6 (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have pow7 (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[val3,val7,step,powSix,powSeven,pow6,pow7,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first (n a b:BF64) (x y:F):
 η n+x*(η a)^64+y*(η b)^128=val3 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[val3,map_pow];ring
private def nt (j:ℕ):BF64:=atIndex row21 j
private def early (j:ℕ):Tri:=
 ⟨nt j,if 6<=j then FastBF64.fastPow2 (nt (j-6)) 6 else 0,if 7<=j then FastBF64.fastPow2 (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (early (j-6)) (early (j-7))
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem uBd5 (U:F[X]) (i j:ℕ) (h:j<= i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[<-pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem rec67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ):
 atU U j=η (nt j)+x*(if 6<=j then atU U (j-6) else 0)^64+
 y*(if 7<=j then atU U (j-7) else 0)^128:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then atU U (j-i) else 0)^(2^i):=by
  split
  ·exact uBd5 U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold atU nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem uAhQ (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (hj:j<=11):
 atU U j=val3 η (early j) x y:=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[rec67 η U x y eq i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[rec67 η U x y eq j]
 simp only[early,powSix,powSeven]
 by_cases j6:6<=j
 ·rw[ite_eq_left j6,ite_eq_left j6,base _ (by omega)]
  by_cases j7:7<=j
  ·rw[ite_eq_left j7,ite_eq_left j7,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right j7,ite_eq_right j7]
  simp [val3,map_pow,mul_comm]
 rw[ite_eq_right j6,ite_eq_right j6,ite_eq_right (show ¬7<=j by omega),ite_eq_right (show ¬7<=j by omega)]
 simp[val3]
private theorem uAVU (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (jl:12<=j) (jh:j<=17):
 atU U j=val7 η (part j) x y:=by
 rw[rec67 η U x y eq j,ite_eq_left (by omega),ite_eq_left (by omega),
    uAhQ η U x y eq _ (by omega),uAhQ η U x y eq _ (by omega),link]
 rfl
private def t0:Tri:=⟨(elt 0x77a3788f548ccee4),(elt 0xa5611996b481e2c0),(elt 0x2d9a888a3ea15440)⟩
private def rel0:Row:=basis t0 1 0 0
private theorem init0 (x y:F) (rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel0 x y=0:=by
 have ident:rel0=(plus7 (plus7 (sc7 (elt 0x32713b1147853a0e) (part 15)) (sc7 (elt 0x2ff9d92e7ac81ea9) (part 16))) (sc7 (elt 0xd833b80ef2434bf6) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(elt 0x1bc99fb00dc2ce12),(elt 0x3f6289b5e9ddfbf6),(elt 0xbf0061ccf15a5672)⟩
private def rel1:Row:=basis t1 0 1 0
private theorem init1 (x y:F) (rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel1 x y=0:=by
 have ident:rel1=(plus7 (plus7 (sc7 (elt 0xccc8f75042749136) (part 15)) (sc7 (elt 0xc74dc36558e10aa0) (part 16))) (sc7 (elt 0x62d3ee461247361b) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(elt 0x65056ecbe65ddc76),(elt 0x571abcdd5b8e9795),(elt 0x90dc6319cdd5af53)⟩
private def rel2:Row:=basis t2 0 0 1
private theorem init2 (x y:F) (rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0):
 val7 η rel2 x y=0:=by
 have ident:rel2=(plus7 (plus7 (sc7 (elt 0xccab8b22584b53d7) (part 15)) (sc7 (elt 0x7fb1d32dce7dde18) (part 16))) (sc7 (elt 0x92c2a8d0b3289ee8) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def reduce (q:Row):Row:=plus7 (plus7 (plus7 q (sc7 q.d rel0)) (sc7 q.e rel1)) (sc7 q.f rel2)
private theorem reduced (x y:F) (rows:∀j:ℕ,15<=j->j<=17->val7 η (part j) x y=0)
 (q:Row):val7 η (reduce q) x y=val7 η q x y:=by
 simp only[reduce,add7,mul7,init0 η x y rows,init1 η x y rows,init2 η x y rows,mul_zero,add_zero]
private def t11:Tri:=⟨(elt 92055202510182831),(elt 0x6c99afaa4429a04c),(elt 0x8f588d50acee217)⟩
private def t12:Tri:=⟨(elt 0x7effcd77118fa9d7),(elt 0x1d51008d1cb91a14),(elt 0x4f5ac3874792c5ba)⟩
private def t13:Tri:=⟨(elt 0xe764ca882008a7b1),(elt 0xbd135ebae598256b),(elt 0x62cfca9cd5692a95)⟩
private def t14:Tri:=⟨(elt 0x1465f1aaf09b823c),(elt 0xb5efb81d23571057),(elt 0x9c70d052732c82d4)⟩
private def t15:Tri:=⟨0,0,0⟩
theorem uA91 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (bound:U.natDegree<32768):False:=by
 have high (j:ℕ) (lo:15<=j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15<=j) (hi:j<=17):val7 η (part j) x y=0:=by
  rw[<-uAVU η U x y eq j (by omega) hi,high j lo]
 have c11:atU U 11=val3 η t11 x y:=by
  rw[uAhQ η U x y eq 11 (by decide),show early 11=t11 by decide +kernel]
 have c15:atU U 15=val3 η t15 x y:=by rw[high _ (by decide)];simp [t15,val3]
 have c12:atU U 12=val3 η t12 x y:=by
  rw[uAVU η U x y eq 12 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 12)=basis t12 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c13:atU U 13=val3 η t13 x y:=by
  rw[uAVU η U x y eq 13 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 13)=basis t13 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c14:atU U 14=val3 η t14 x y:=by
  rw[uAVU η U x y eq 14 (by decide) (by decide),<-reduced η x y rows,
    show reduce (part 14)=basis t14 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have r18:val7 η (reduce (step (nt 18) t12 t11)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c12,<-c11]
  have e:=rec67 η U x y eq 18
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r19:val7 η (reduce (step (nt 19) t13 t12)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c13,<-c12]
  have e:=rec67 η U x y eq 19
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r20:val7 η (reduce (step (nt 20) t14 t13)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c14,<-c13]
  have e:=rec67 η U x y eq 20
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r21:val7 η (reduce (step (nt 21) t15 t14)) x y=0:=by
  rw[reduced η x y rows,<-link,<-c15,<-c14]
  have e:=rec67 η U x y eq 21
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have cert:(plus7 (plus7 (plus7 (sc7 (elt 0x7c768774abca1f2c) (reduce (step (nt 18) t12 t11))) (sc7 (elt 0xaa778cb254975b19) (reduce (step (nt 19) t13 t12)))) (sc7 (elt 0x1cc480fafd1c0c6a) (reduce (step (nt 20) t14 t13)))) (sc7 (elt 0xc2e53a4776c5655) (reduce (step (nt 21) t15 t14))))=⟨1,0,0,0,0,0,0⟩:=by decide +kernel
 have obs:=congrArg (fun r=>val7 η r x y) cert
 simp only[add7,mul7,r18,r19,r20,r21,mul_zero,add_zero] at obs
 simp [val7] at obs
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end
section
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open ucw Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
def rowY:List BF64:=[elt 0xffcf359ea65baeb3,elt 0x76c0795493fcf409,elt 0xa40ffd4e06ea1aa1,elt 0x8a99eb0c5e3c1eda,elt 0xef3c7477ff8d5acc,elt 0xf9ac7625f5d22961]
def rowH:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,elt 1]
def rowT:List BF64:=[elt 0xe96c7ceae8d15dc1,elt 0x80a7609bd095b0d0,elt 0x19dcf195134e6966,elt 0xd88409a3b227d5c1,elt 0x65e491b298f1e59a]
def rowZ:List BF64:=[elt 0xf1852c9720e8a385,elt 0x2a035f7810c5511b,elt 0x4a873f63810aae22,elt 0x97f7c5aaf122909e]
private theorem splitH:ujv=plus rowY (ucw.shift 6 rowH):=by decide +kernel
private theorem splitL:ucw.sq ueg=plus (plus rowT (ucw.scale (elt 0x927cc21a760e432c) ueg)) (ucw.shift 6 [elt 0x2cac6141d5191de5]):=by decide +kernel
private theorem splitY:rowY=plus (plus (ucw.scale (elt 0x8a4f01d937e5ad23) ueg) (ucw.scale (elt 0xbab012093fc9647d) rowT)) rowZ:=by decide +kernel
theorem high67:linear η ujv=linear η rowY+(linear η rowH)^64:=by
 unfold linear
 rw[splitH,lplus,lshift]
 rfl
theorem degH67:(linear η rowH).natDegree=512:=
 udv η rowH 9 (by decide) (by decide +kernel)
def unt:Shape (linear η ueg) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 0x927cc21a760e432c)
 γ:=η (elt 0x8a4f01d937e5ad23)
 δ:=η (elt 0xbab012093fc9647d)
 q:=(linear η [elt 0x2cac6141d5191de5])^64
 dl:=udv η ueg 5 (by decide) (by decide +kernel)
 dy:=udv η rowY 5 (by decide) (by decide +kernel)
 dt:=udv η rowT 4 (by decide) (by decide +kernel)
 dz:=udv η rowZ 3 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[<-lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl
theorem u0G (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,atIndex]
 | cons a as=>
  rw[uAA7,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]
theorem u1v:∃ a:F,a≠0 /\ derivative (linear η ueg)=C a:=
 ⟨_, (map_ne_zero η).mpr (show atIndex ueg 0≠0 from by decide +kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem uATS {d f g t h l y:F[X]} (s:Shape l y)
 (dh:h.natDegree=512) (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0 /\ f.natDegree<=4 /\ t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64
 obtain ⟨hw,_,fw,_,_⟩:=u5Y s d f g
 have dw:w.natDegree=t.natDegree:=by
  have wy:w=t-y:=by unfold w;rw[high];ring
  apply le_antisymm
  ·rw[wy];exact (natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree<=max y.natDegree w.natDegree:=by
   rw[high];apply natDegree_add_le
  rw[s.dy] at m;omega
 have hr:=hw.rest
 change w.natDegree%64=0 \/ w.natDegree%64=16 \/ w.natDegree%64=32 at hr
 change 64*f.natDegree<=w.natDegree at fw
 have dt:t.natDegree=256:=by omega
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 refine ⟨?_,by omega,dt⟩
 by_cases z:d=0
 ·simp[z]
 have big:=natDegree_mul z (pow_ne_zero 2 tn)
 rw[natDegree_pow] at big
 have small:(f*t).natDegree<=f.natDegree+t.natDegree:=natDegree_mul_le
 rw[low,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at dh
 ·omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega
private theorem uDKY {d f g t h l y:F[X]} (dt:t.natDegree=256)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree<=4) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[<-hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^64*derivative l:=by
  conv => lhs;rw[high]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have fn:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have td:(derivative t).natDegree=64*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 64 fn) dn)
  rw[natDegree_pow] at mul
  rw[d2,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,dl,add_zero]
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have nf:derivative t≠0:=by intro z;rw[z,natDegree_zero] at td;omega
 have md:=natDegree_mul fn nf
 have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[d1,add_assoc] at dh
 by_cases z:derivative f=0
 ·rw[z,zero_mul,zero_add] at dh;omega
 have vd:=natDegree_mul z tn
 have fd:=natDegree_derivative_le f
 rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega
theorem thin67 (η:BF64 →+* F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):
 d.natDegree=0 /\ f.natDegree=0:=by
 obtain ⟨dz,df',dt⟩:=uATS (unt η) (degH67 η) lo hi dd df dg low high
 obtain ⟨r,nr,dr⟩:=u1v η
 exact ⟨dz,uDKY dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dz df' dg low high⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitThin67
section UnitUnit67
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
theorem plus64 (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
private theorem join67 {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[low,plus64,plus64,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm := (ring_nf;try simp [CharTwo.two_eq_zero])) -high
private theorem uAPg (η:BF64 →+* F):
 linear η row21=linear η ueg+(linear η ujv)^64:=by
 have j:row21=plus ueg (ucw.shift 6 ujv):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
theorem uBgn (η:BF64 →+* F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):False:=by
 obtain ⟨d0,f0⟩:=thin67 η lo hi dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η ueg
 let U:=l+t^64
 apply uA91 η U ((v^64)^64) ((u^64)^64)
 ·rw[uAPg,high67,join67 low high,<-ue,<-ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[plus64,plus64,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^64+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(unt η).dl
 rw[natDegree_pow,dl];omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem uBhE [IsAlgClosed F] {e c M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x<=2):
 c.natDegree=0 /\ e.natDegree=0:=by
 have cz:c.natDegree=0:=by
  by_contra nz
  have nd:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c nd
  have dv:(Polynomial.X-C x)^64∣e*M:=eq ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero en mn)).mpr dv
  rw[rootMultiplicity_mul (mul_ne_zero en mn)] at m
  have h:=cap x
  have t:e.rootMultiplicity x<=e.natDegree:=by
   classical
   rw[<-count_roots]
   exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree eq
 rw[natDegree_pow,natDegree_mul en mn,cz] at h
 exact ⟨cz,by omega⟩
private theorem quo67 {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v /\ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[<-hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩
theorem unit67 [IsAlgClosed F] (η:BF64 →+* F) {c d f g p e M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (hp:246<=p.natDegree) (dp:p.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x<=2)
 (low:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^64=e*(linear η rowY*c^64+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 obtain ⟨cz,ez⟩:=uBhE mn cn en de eq cap
 obtain ⟨t,tp,td⟩:=quo67 en ez p
 obtain ⟨D,du,Dd⟩:=quo67 cn cz d
 obtain ⟨B,bu,Bd⟩:=quo67 cn cz f
 obtain ⟨G,gu,Gd⟩:=quo67 cn cz g
 apply uBgn (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[<-CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 64 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitUnit67
end
