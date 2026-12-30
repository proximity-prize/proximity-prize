import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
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
private lemma uCGQ (f:Frame S P D h l p)(j:S.e.natDegree=0)(i:p.coeff 3=0) :
  ∃ q:F[X],q.natDegree<= p.natDegree /\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree /\
   Universal S 1 (h+q)/\Universal S 1 (l+q^P)/\q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp j;have c:z≠0:=by intro k;apply f.en;rw[<-hz,k,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q;rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ c,map_one,one_mul]
 have d:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have g:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he;have z:=univ R σ x y nil hJ hU he;rw[<-eq,map_mul] at z;apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp;rw[mul_zero];exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[<-d,natDegree_C_mul c],
  by rw[<-g,natDegree_C_mul (pow_ne_zero _ c)],zero c d ?_,zero (pow_ne_zero _ c) g ?_,by simp[q,coeff_C_mul,i]⟩
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil;rw[nil,add_zero];exact hJ
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil;rw[nil,add_zero];exact hU
private lemma four_rank (η:BF64 →+* F)(d c:List BF64)(a b k m s j:ℕ)(f:Frame S (2^j) D (linear η c) (linear η d) p)(g:S.e.natDegree=0)(dp:p.natDegree<=4)(o:p.coeff 3=0)(l:2^b*p.natDegree<2^s)(aa:2^a*S.U.natDegree<=2^(k+m))(ab:2^b*S.J.natDegree<=2^(k+m))(ac:m<(a+1)+(b+1))(w:Fin (a+1) ⊕ Fin (b+1) -> List BF64)(ae:∀ i,s+(w i).length<=j)(ad:∀ i t,dot s (w i) (labels a b d c t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp g;have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=uCGQ f g o
 have h:Sparse q:=by
  intro n pos nc;have tn: n<=4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  .exact ⟨0,rfl⟩
  .exact ⟨1,rfl⟩
  .exact False.elim (nc qeq)
  .exact ⟨2,rfl⟩
 let u:=linear η d+q^(2^j);let v:=linear η c+q;apply sparse_cut S (orbit a b u v) k m
 .rintro (i|i)
  .exact ((ueW η d).add (h.twist j)).twist _
  .exact ((ueW η c).add h).twist _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= a by omega))).trans aa
  .change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= b by omega))).trans ab
 .rintro (i|i) R _ _ σ x y nil hJ hU he
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 .apply recover η s w _ _ ad
  rintro i (t|t) n low high
  .have nj:n< j:=high.trans_le (ae i)
   rw[orbit,labels,<-ujc];unfold u;rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne;obtain ⟨r,hr,_⟩:=uiL _ _ _ ne;have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp);have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  .rw[orbit,labels,<-ujc]
   unfold v;rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left];apply coeff_eq_zero_of_natDegree_lt;rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<= b by omega)) dq) (l.trans_le (Nat.pow_le_pow_right (by decide) low))
 .simpa only [Fintype.card_sum,Fintype.card_fin] using ac
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def u6l:Ix->List BF64:=
 Sum.elim ![[elt 0x3e3ade09d2d121c2,elt 0x98eb5d40d464bac4,elt 0x9f3f033500795e86,elt 0x3fbce990e0a1cf84,elt 0x7fbddd7bacf2ed9,elt 0xa11257d68706d450],[elt 0x465bbdda54ea87fc,elt 0x9970356d3b143c4b,elt 0x60d8ca9bc8c8d45f,elt 0xd1534dd4d0bf1392,elt 0x4dabc4b0d01537d4,elt 0xedba0f3f02f83bff],[elt 0xec1aee0e43bcef06,elt 0x791b1433405de5d5,elt 0x7b8199f18bcf3c51,elt 0x3d60f489e307674a,elt 0x44464e074b5ad8b4,elt 0xafb4a5b82586d166],[elt 0x6e7a546dc34bdfd8,elt 0x7f51ebc051873053,elt 0xa25b09a9c8b9e368,elt 0xe99356be2846a22c,elt 0x70642970d676510f,elt 0x50cec32802402fcb]]
  ![[elt 0x9dcd2d3f85275498,elt 0x512989b8b004dd1e,elt 0x62d177cbf09b230a,elt 0x947b5c032f79df75,elt 0xd9ede797f151c820,elt 0xdf33d230e9aa8580],[elt 0x50d286b9cb24a21e,elt 0xf03843a6165e0699,elt 0xc95938c5a96494fd,elt 0xdae500536f6216f4,elt 0xdc87d32228ba5e98,elt 0xa3def0c49cf7408f]]
private def uBfq:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private lemma uAAE:labels 3 1 low7 high7 (Sum.inl 0)=uBfq:=by decide +kernel
private def uBfr:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private lemma uAAF:labels 3 1 low7 high7 (Sum.inl 1)=uBfr:=by decide +kernel
private def uBfs:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private lemma uAAG:labels 3 1 low7 high7 (Sum.inl 2)=uBfs:=by decide +kernel
private def uBft:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private lemma uAAH:labels 3 1 low7 high7 (Sum.inl 3)=uBft:=by decide +kernel
private def uBfu:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private lemma uAAI:labels 3 1 low7 high7 (Sum.inr 0)=uBfu:=by decide +kernel
private def uBfv:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private lemma uAAJ:labels 3 1 low7 high7 (Sum.inr 1)=uBfv:=by decide +kernel
private lemma uDIZ:∀ t:Ix,dot 3 (u6l (Sum.inl 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
private lemma uDIa:∀ t:Ix,dot 3 (u6l (Sum.inl 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
private lemma uDIb:∀ t:Ix,dot 3 (u6l (Sum.inl 2)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
private lemma uDIc:∀ t:Ix,dot 3 (u6l (Sum.inl 3)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
private lemma uDId:∀ t:Ix,dot 3 (u6l (Sum.inr 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
private lemma uDIe:∀ t:Ix,dot 3 (u6l (Sum.inr 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAAE];decide +kernel
 .erw[uAAF];decide +kernel
 .erw[uAAG];decide +kernel
 .erw[uAAH];decide +kernel
 .erw[uAAI];decide +kernel
 .erw[uAAJ];decide +kernel
lemma rank72 (η:BF64 →+* F)(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(a:S.e.natDegree=0)(b:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top;have d:=f.jd
 apply u1d η low7 high7 3 1 8 5 3 9 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) u6l
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact uDIZ
 .exact uDIa
 .exact uDIb
 .exact uDIc
 .exact uDId
 .exact uDIe
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def uvg:Ix->List BF64:=
 Sum.elim ![[elt 0x512eac2a560ff72a,elt 0x8e1f85b33779097b,elt 0x896258379bc6427d,elt 0xb871b09e17d9fcfc,elt 0xae982a406462036e,elt 0xa78361caa9124e8a],[elt 0x8c0834f178c38f9d,elt 0xaf45092d5ef79653,elt 0x167142229cac4896,elt 0x228125af054167e8,elt 0x9c74511c8a6a91f1,elt 0x9df89dadf35c5b17],[elt 0x94bda33aca1057e0,elt 0xe44aaa851a591a75,elt 0x1c3f2e709e20d8a5,elt 0x4338e0f0fd6b1b7,elt 0x93ffe96f7526ff0,elt 0x450d3cf59c3ed90b]]
  ![[elt 0xbed0920e5b38afeb,elt 0x2ac5a9d8eaa52a96,elt 0xd4e316956ece834c,elt 0x704c6883571a3a45,elt 0x7628e15468cc1616,elt 0xa7aa76567001c84d],[elt 0x8f0bbfb8d6534af3,elt 0xd70f2adeb4198a81,elt 0x7edc3bbc6c332d1b,elt 0x95f5abd4cf98bcfe,elt 0xd3558efff482ce05,elt 0x1968318840174bf2],[elt 0xecc1c6caa45ab403,elt 0x769a19fa7008a939,elt 0xb45570896eaff800,elt 0x4a3e065df31b9c5b,elt 0xb289690c0f7738b0,elt 0x3e82c5c10e969a6f]]
private def uAa1:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
private lemma uxy:labels 2 2 low8 high8 (Sum.inl 0)=uAa1:=by decide +kernel
private def uAa2:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26]
private lemma uxz:labels 2 2 low8 high8 (Sum.inl 1)=uAa2:=by decide +kernel
private def uAa3:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64]
private lemma ux1:labels 2 2 low8 high8 (Sum.inl 2)=uAa3:=by decide +kernel
private def uAa4:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,elt 1]
private lemma ux2:labels 2 2 low8 high8 (Sum.inr 0)=uAa4:=by decide +kernel
private def uBf8:List BF64:=[0,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private lemma uAAK:labels 2 2 low8 high8 (Sum.inr 1)=uBf8:=by decide +kernel
private def uBf9:List BF64:=[0,0,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private lemma uAAL:labels 2 2 low8 high8 (Sum.inr 2)=uBf9:=by decide +kernel
private lemma uDIk:∀ t:Ix,dot 4 (uvg (Sum.inl 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
private lemma uDIl:∀ t:Ix,dot 4 (uvg (Sum.inl 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
private lemma uDIm:∀ t:Ix,dot 4 (uvg (Sum.inl 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
private lemma uDIn:∀ t:Ix,dot 4 (uvg (Sum.inr 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
private lemma uDIo:∀ t:Ix,dot 4 (uvg (Sum.inr 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
private lemma uDIp:∀ t:Ix,dot 4 (uvg (Sum.inr 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide +kernel
 .erw[uxz];decide +kernel
 .erw[ux1];decide +kernel
 .erw[ux2];decide +kernel
 .erw[uAAK];decide +kernel
 .erw[uAAL];decide +kernel
lemma rank82 (η:BF64 →+* F)(f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(a:S.e.natDegree=0)(b:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top;have d:=f.jd
 apply u1d η low8 high8 2 2 8 5 4 10 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact uDIk
 .exact uDIl
 .exact uDIm
 .exact uDIn
 .exact uDIo
 .exact uDIp
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def utZ:Ix->List BF64:=
 Sum.elim ![[elt 0x333787dc34310de0,elt 0xae94d45f53cbd53f,elt 0x6a4d5dae50fd1853,elt 0x6e9943614b2ae11e,elt 0xa3c2c721df7d2cc3,elt 0x9e51cb342e4de4c3,elt 0x297cba45b65490aa],[elt 0x9ff320b88da5b0f3,elt 0x841c3be7480d58d0,elt 0x44799037470f7510,elt 0x6b1676916c024339,elt 0x568b4cda2c988b03,elt 0xd28977f37185dd8,elt 0x1bf191fbbff44748],[elt 0x6bb3c7221b41925d,elt 0xa2598307bfe88994,elt 0xfa9b2740779a1905,elt 0x58ec8302fdc5c244,elt 0x6a5e993a4c0073ed,elt 0x7a9981239856c467,elt 0x774a04b9b51d0277]]
  ![[elt 0x30c81b69785aa9c4,elt 0xb347783e79e4a002,elt 0x4656118ef66eecf,elt 0x484b1634ccffb0bf,elt 0xba31fd609a7b6ddc,elt 0x49fc9d81373088fc,elt 0xd413234c0c60a3e6],[elt 0x18452e40b0ee8ca,elt 0x3e114903150ae9fb,elt 0xc247b92e5d0b094e,elt 0x5231852f0a1ce59d,elt 0x9ff6f74a08de880c,elt 0xfa96e074c04cc783,elt 0xba9a723b2d6f7a52],[elt 0x18a468f059b093ee,elt 0x8ea243c87a8f00a2,elt 0x2830807c7b25c52e,elt 0x6352cac6c11d2f7e,elt 0x5ba67bbe9b90e27a,elt 0xd1eb4b4f045ea0ca,elt 0x98da8f059519ce1d],[elt 0xb7687bf821a8fc69,elt 0x54318031ff68ccd7,elt 0x9f2316b4ae0f8e2d,elt 0x8eff4dd07000af5b,elt 0x82e685ca14ee1611,elt 0xbcba139c89de78de,elt 0x9a5aa864054901c7]]
private def uAa5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b]
private lemma uvY:labels 2 3 low9 high9 (Sum.inl 0)=uAa5:=by decide +kernel
private def uAa6:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542]
private lemma uvZ:labels 2 3 low9 high9 (Sum.inl 1)=uAa6:=by decide +kernel
private def uAa7:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64,elt 0xfb4125d2640a1059]
private lemma uva:labels 2 3 low9 high9 (Sum.inl 2)=uAa7:=by decide +kernel
private def uAa8:List BF64:=[elt 0xa9d885094f9a8f54,elt 0x3d898147ceffb898,elt 0xce46d3a95372dfb6,elt 0xb8adbb00db82d99,elt 0xd854c95832b611d8,elt 0xc7deffd745a398b9,elt 0x5ffb17f6e9e72aae,elt 0xc15786d36742a8ea,elt 0xc0f4538ce2404be,elt 0x54bbd143c49c34ed,elt 1]
private lemma uvb:labels 2 3 low9 high9 (Sum.inr 0)=uAa8:=by decide +kernel
private def uAa9:List BF64:=[0,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,elt 1]
private lemma uvc:labels 2 3 low9 high9 (Sum.inr 1)=uAa9:=by decide +kernel
private def uBgF:List BF64:=[0,0,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private lemma u6d:labels 2 3 low9 high9 (Sum.inr 2)=uBgF:=by decide +kernel
private def uBgG:List BF64:=[0,0,0,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private lemma u6e:labels 2 3 low9 high9 (Sum.inr 3)=uBgG:=by decide +kernel
private lemma uDIv:∀ t:Ix,dot 4 (utZ (Sum.inl 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDIw:∀ t:Ix,dot 4 (utZ (Sum.inl 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDIx:∀ t:Ix,dot 4 (utZ (Sum.inl 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDIy:∀ t:Ix,dot 4 (utZ (Sum.inr 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDIz:∀ t:Ix,dot 4 (utZ (Sum.inr 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDI0:∀ t:Ix,dot 4 (utZ (Sum.inr 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
private lemma uDI1:∀ t:Ix,dot 4 (utZ (Sum.inr 3)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide +kernel
 .erw[uvZ];decide +kernel
 .erw[uva];decide +kernel
 .erw[uvb];decide +kernel
 .erw[uvc];decide +kernel
 .erw[u6d];decide +kernel
 .erw[u6e];decide +kernel
lemma rank91 (η:BF64 →+* F)(f:Frame S 2048 1024 (linear η high9) (linear η low9) p)(a:S.e.natDegree=0)(b:p.natDegree<=1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top;have d:=f.jd
 apply u1d η low9 high9 2 3 7 6 4 11 f a (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact uDIv
 .exact uDIw
 .exact uDIx
 .exact uDIy
 .exact uDIz
 .exact uDI0
 .exact uDI1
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
private lemma w92_inv (i:Ix):∀ t:Ix,dot 5 (w92 i) (labels 1 3 low9 high9 t)=
  if i=t then 1 else 0:=by
 rintro (t|t)<;>rcases i with (i|i)<;>fin_cases i<;>fin_cases t<;>decide +kernel
lemma rank92 (η:BF64 →+* F)(f:Frame S 2048 1024 (linear η high9) (linear η low9) p)(a:S.e.natDegree=0)(c:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top;have d:=f.jd;have b:p.coeff 3=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 apply four_rank η low9 high9 1 3 8 5 5 11 f a (by omega) b
  (by omega) (by omega) (by omega) (by decide) w92
 .rintro (i|i)<;>fin_cases i<;>decide
 exact w92_inv
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def uAAZ:Ix->List BF64:=
 Sum.elim ![[elt 0xd85c23dca0c0b38b,elt 0x9980d943de705b8b,elt 0xf3e896aa299dba52,elt 0xf9a70085ec7b19c3,elt 0x1135c710aa49e62a],[elt 0xfdff3a9a04eee06a,elt 0xbac3e4d1309b3099,elt 0x23179f14895dcb80,elt 0xcaff5c7d065b644e,elt 0x9ecf7f99ca591988],[elt 0x85ff68aa31f0660,elt 0x247346513c722680,elt 0x7a647a336c09c104,elt 0x4b0b1bb37c6f8def,elt 0xfb9242c40bbcc82a]]
  ![[elt 0xda39522d10360939,elt 0xc5a13e5c6c58b069,elt 0x94a3c24ac95dac1f,elt 0x2407500bd8cf67fd,elt 0xc7eda673f27ce871],[elt 0xab34e302ab3f74b2,elt 0x82a7528b1357ecd5,elt 0xb7aea9b61da50a33,elt 0x936944644bbea3bb,elt 0x72feca09604cccdd]]
private def uBfw:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private lemma uAEI:labels 2 1 low7 high7 (Sum.inl 0)=uBfw:=by decide +kernel
private def uBfx:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private lemma uAEJ:labels 2 1 low7 high7 (Sum.inl 1)=uBfx:=by decide +kernel
private def uBfy:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private lemma uAEK:labels 2 1 low7 high7 (Sum.inl 2)=uBfy:=by decide +kernel
private def uBfz:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,elt 1]
private lemma uAEL:labels 2 1 low7 high7 (Sum.inr 0)=uBfz:=by decide +kernel
private def uBf0:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]
private lemma uAEM:labels 2 1 low7 high7 (Sum.inr 1)=uBf0:=by decide +kernel
private lemma uDIf:∀ t:Ix,dot 4 (uAAZ (Sum.inl 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEI];decide +kernel
 .erw[uAEJ];decide +kernel
 .erw[uAEK];decide +kernel
 .erw[uAEL];decide +kernel
 .erw[uAEM];decide +kernel
private lemma uDIg:∀ t:Ix,dot 4 (uAAZ (Sum.inl 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEI];decide +kernel
 .erw[uAEJ];decide +kernel
 .erw[uAEK];decide +kernel
 .erw[uAEL];decide +kernel
 .erw[uAEM];decide +kernel
private lemma uDIh:∀ t:Ix,dot 4 (uAAZ (Sum.inl 2)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEI];decide +kernel
 .erw[uAEJ];decide +kernel
 .erw[uAEK];decide +kernel
 .erw[uAEL];decide +kernel
 .erw[uAEM];decide +kernel
private lemma uDIi:∀ t:Ix,dot 4 (uAAZ (Sum.inr 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEI];decide +kernel
 .erw[uAEJ];decide +kernel
 .erw[uAEK];decide +kernel
 .erw[uAEL];decide +kernel
 .erw[uAEM];decide +kernel
private lemma uDIj:∀ t:Ix,dot 4 (uAAZ (Sum.inr 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEI];decide +kernel
 .erw[uAEJ];decide +kernel
 .erw[uAEK];decide +kernel
 .erw[uAEL];decide +kernel
 .erw[uAEM];decide +kernel
lemma rank74 (η:BF64 →+* F)(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(b:S.e.natDegree=0)(c:p.natDegree<=4)(a:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top;have d:=f.jd
 apply four_rank η low7 high7 2 1 9 4 4 9 f b (by omega) a
  (by omega) (by omega) (by omega) (by decide) uAAZ
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact uDIf
 .exact uDIg
 .exact uDIh
 .exact uDIi
 .exact uDIj
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def uAAa:Ix->List BF64:=
 Sum.elim ![[elt 0x5d8e87dc5b0ddb7b,elt 0x58894209f30c43b1,elt 0x359c3f9102c4a738,elt 0x92943a65c078bdb0,elt 0x1e479f59b1cdf679],[elt 0xd7130cb7aba36260,elt 0x2a664235e94e274b,elt 0xac2567dad8797e91,elt 0x4cc7778aea8acb86,elt 0x59c21930ae2dd160]]
  ![[elt 0x798fa451dcd9bfd2,elt 0x772795fa6a351c19,elt 0xbb61224f01eebd7e,elt 0xd35b050122076636,elt 0x70da51485b8c8fdf],[elt 0x209eefe8569af135,elt 0xfe2b22d7164cb5f1,elt 0x8ca86732baf5aed0,elt 0x525d4f0001470c1f,elt 0xda739a7997b291e3],[elt 0xaf9f481612f12156,elt 0x286a252d5a785cdc,elt 0xa90811cfd4e6fd39,elt 0x98020ca02960933e,elt 0xeb9a0a7b8f2a318d]]
private def uBgA:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d]
private lemma uAEN:labels 1 2 low8 high8 (Sum.inl 0)=uBgA:=by decide +kernel
private def uBgB:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26]
private lemma uAEO:labels 1 2 low8 high8 (Sum.inl 1)=uBgB:=by decide +kernel
private def uBgC:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
private lemma uAEP:labels 1 2 low8 high8 (Sum.inr 0)=uBgC:=by decide +kernel
private def uBgD:List BF64:=[0,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private lemma uAEQ:labels 1 2 low8 high8 (Sum.inr 1)=uBgD:=by decide +kernel
private def uBgE:List BF64:=[0,0,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private lemma uAER:labels 1 2 low8 high8 (Sum.inr 2)=uBgE:=by decide +kernel
private lemma uDIq:∀ t:Ix,dot 5 (uAAa (Sum.inl 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEN];decide +kernel
 .erw[uAEO];decide +kernel
 .erw[uAEP];decide +kernel
 .erw[uAEQ];decide +kernel
 .erw[uAER];decide +kernel
private lemma uDIr:∀ t:Ix,dot 5 (uAAa (Sum.inl 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEN];decide +kernel
 .erw[uAEO];decide +kernel
 .erw[uAEP];decide +kernel
 .erw[uAEQ];decide +kernel
 .erw[uAER];decide +kernel
private lemma uDIs:∀ t:Ix,dot 5 (uAAa (Sum.inr 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEN];decide +kernel
 .erw[uAEO];decide +kernel
 .erw[uAEP];decide +kernel
 .erw[uAEQ];decide +kernel
 .erw[uAER];decide +kernel
private lemma uDIt:∀ t:Ix,dot 5 (uAAa (Sum.inr 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEN];decide +kernel
 .erw[uAEO];decide +kernel
 .erw[uAEP];decide +kernel
 .erw[uAEQ];decide +kernel
 .erw[uAER];decide +kernel
private lemma uDIu:∀ t:Ix,dot 5 (uAAa (Sum.inr 2)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uAEN];decide +kernel
 .erw[uAEO];decide +kernel
 .erw[uAEP];decide +kernel
 .erw[uAEQ];decide +kernel
 .erw[uAER];decide +kernel
lemma rank84 (η:BF64 →+* F)(f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(b:S.e.natDegree=0)(c:p.natDegree<=4)(a:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top;have d:=f.jd
 apply four_rank η low8 high8 1 2 9 4 5 10 f b (by omega) a
  (by omega) (by omega) (by omega) (by decide) uAAa
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact uDIq
 .exact uDIr
 .exact uDIs
 .exact uDIt
 .exact uDIu
