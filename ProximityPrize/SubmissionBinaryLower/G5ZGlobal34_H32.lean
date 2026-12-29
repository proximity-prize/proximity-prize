import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
noncomputable section
namespace BF64CertsS64
open Polynomial ProximityPrize.SubmissionBinaryLower.ucw ProximityPrize.SubmissionBinaryLower.ucG
open CompPoly.RabinCert.Binary
open ProximityPrize.SubmissionBinaryLower.ucG.umz
open scoped BigOperators Classical
local notation (priority := high) "X" => Polynomial.X
def B16:ℕ:=2 ^ 16
def B32:ℕ:=2 ^ 32
def B48:ℕ:=2 ^ 48
def B64:ℕ:=2 ^ 64
def B128:ℕ:=2 ^ 128
def B192:ℕ:=2 ^ 192
def B256:ℕ:=2 ^ 256
def B512:ℕ:=B256*B256
def B768:ℕ:=B512*B256
def B1024:ℕ:=B512*B512
def B2048:ℕ:=B1024*B1024
def nBase:ℕ:=1+B16+B48+B64+B1024
theorem hB512:B512=2 ^ 512:=by rw [B512,B256,<- pow_add]
theorem hB768:B768=2 ^ 768:=by rw [B768,hB512,B256,<- pow_add]
theorem hB1024:B1024=2 ^ 1024:=by rw [B1024,hB512,<- pow_add]
theorem hB2048:B2048=2 ^ 2048:=by rw [B2048,hB1024,<- pow_add]
theorem B2048_eq:B2048=B16 ^ 128:=by rw [hB2048,B16,<- pow_mul]
def bitsVal4 (w:ℕ):ℕ:=
 w % 2+(w / 2 % 2)*B16+(w / 4 % 2)*B32+(w / 8 % 2)*B48
def bitsVal16 (w:ℕ):ℕ:=
 bitsVal4 w+bitsVal4 (w / 16)*B64+bitsVal4 (w / 256)*B128+bitsVal4 (w / 4096)*B192
def bitsVal64 (w:ℕ):ℕ:=
 bitsVal16 w+bitsVal16 (w / 65536)*B256+bitsVal16 (w / 4294967296)*B512+bitsVal16 (w / 281474976710656)*B768
def wordsVal:List ℕ->ℕ
 | [] => 0
 | w :: ws => bitsVal64 w+wordsVal ws*B2048
def pow2Block:ℕ->ℕ
 | 0 => B16
 | k+1 => let p:=pow2Block k;p*p
def onesPow:ℕ->ℕ
 | 0 => 1
 | k+1 => let o:=onesPow k;o+o*pow2Block k
def checkKron3Core (k lhs rhs:ℕ):Bool:=
 (rhs<=lhs) && (lhs-rhs < pow2Block k) && (((lhs-rhs) &&& (0xc001*onesPow k)) == 0)
theorem checkKron3Core_spec (k lhs rhs:ℕ) (h:checkKron3Core k lhs rhs=true) :
 rhs<=lhs/\lhs-rhs < pow2Block k/\(lhs-rhs) &&& (0xc001*onesPow k)=0:=by
 unfold checkKron3Core at h
 simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
def checkKron3 (A1 B1 A2 B2 A3 B3 Tgt Qb:List ℕ):Bool:=
 checkKron3Core 16
  (wordsVal A1*wordsVal B1+wordsVal A2*wordsVal B2+wordsVal A3*wordsVal B3+8*onesPow 16)
  (wordsVal Tgt+nBase*wordsVal Qb)
def wordsEval {F:Type} [Field F] (η : BF64 →+* F):List ℕ->F->F
 | [],_ => 0
 | w :: ws,y => η (elt w)+y*wordsEval η ws y
def wordsEval2 {F:Type} [Field F] (η : BF64 →+* F) (ws:List ℕ) (lam z:F):F:=
 ∑ j ∈ Finset.range ws.length,η (elt (ws.getD j 0))*lam ^ (j % 8)*z ^ (j / 8)
def bitsPolyAux:ℕ->ℕ->Polynomial ℕ
 | 0,_ => 0
 | k+1,n => Polynomial.C (n % 2)+Polynomial.X*bitsPolyAux k (n / 2)
def bitsPoly (w:ℕ):Polynomial ℕ:=bitsPolyAux 64 w
theorem bitsPolyAux_add (a b n:ℕ) :
 bitsPolyAux (a+b) n=bitsPolyAux a n+Polynomial.X ^ a*bitsPolyAux b (n / 2 ^ a):=by
 induction a generalizing n with
 | zero => simp [bitsPolyAux]
 | succ a ih =>
  rw [Nat.succ_add,bitsPolyAux,ih (n / 2),bitsPolyAux,Nat.div_div_eq_div_mul]
  rw [show 2*2 ^ a=2 ^ (a+1) by ring]
  ring
theorem eval_bitsPolyAux4 (w:ℕ):(bitsPolyAux 4 w).eval B16=bitsVal4 w:=by
 simp only [bitsPolyAux,eval_add,eval_mul,eval_C,eval_X,eval_zero,bitsVal4,mul_zero,add_zero]
 have h2:B16*B16=B32:=by rw [B16,B32,<- pow_add]
 have h3:B16*(B16*B16)=B48:=by rw [B16,B48,<- pow_add,<- pow_add]
 simp only [Nat.div_div_eq_div_mul]
 rw [<- h2,<- h3];ring
theorem eval_bitsPolyAux16 (w:ℕ):(bitsPolyAux 16 w).eval B16=bitsVal16 w:=by
 have h1:bitsPolyAux 16 w=bitsPolyAux 4 w+Polynomial.X ^ 4*(bitsPolyAux 4 (w / 16) +
  Polynomial.X ^ 4*(bitsPolyAux 4 (w / 256)+Polynomial.X ^ 4*bitsPolyAux 4 (w / 4096))):=by
  rw [show (16:ℕ)=4+12 by decide,bitsPolyAux_add,
   show (12:ℕ)=4+8 by decide,bitsPolyAux_add,
   show (8:ℕ)=4+4 by decide,bitsPolyAux_add]
  simp only [Nat.div_div_eq_div_mul]
  rw [show (2:ℕ) ^ 4=16 by decide,show (16:ℕ)*16=256 by decide,
   show (256:ℕ)*16=4096 by decide]
 rw [h1]
 simp only [eval_add,eval_mul,eval_pow,eval_X,eval_bitsPolyAux4,bitsVal16]
 have p4:B16 ^ 4=B64:=by rw [B16,B64,<- pow_mul]
 have p8:B16 ^ 4*B16 ^ 4=B128:=by rw [p4,B64,B128,<- pow_add]
 have p12:B16 ^ 4*(B16 ^ 4*B16 ^ 4)=B192:=by rw [p4,B64,B192,<- pow_add,<- pow_add]
 rw [<- p12,<- p8,<- p4];ring
theorem eval_bitsPoly (w:ℕ):(bitsPoly w).eval B16=bitsVal64 w:=by
 unfold bitsPoly
 have h1:bitsPolyAux 64 w=bitsPolyAux 16 w+Polynomial.X ^ 16*(bitsPolyAux 16 (w / 65536) +
  Polynomial.X ^ 16*(bitsPolyAux 16 (w / 4294967296)+Polynomial.X ^ 16*bitsPolyAux 16 (w / 281474976710656))):=by
  rw [show (64:ℕ)=16+48 by decide,bitsPolyAux_add,
   show (48:ℕ)=16+32 by decide,bitsPolyAux_add,
   show (32:ℕ)=16+16 by decide,bitsPolyAux_add]
  simp only [Nat.div_div_eq_div_mul]
  rw [show (2:ℕ) ^ 16=65536 by decide,show (65536:ℕ)*65536=4294967296 by decide,
   show (4294967296:ℕ)*65536=281474976710656 by decide]
 rw [h1]
 simp only [eval_add,eval_mul,eval_pow,eval_X,eval_bitsPolyAux16,bitsVal64]
 have p16:B16 ^ 16=B256:=by rw [B16,B256,<- pow_mul]
 have p32:B16 ^ 16*B16 ^ 16=B512:=by rw [p16];rfl
 have p48:B16 ^ 16*(B16 ^ 16*B16 ^ 16)=B768:=by rw [p16,mul_comm B256 (B256*B256)];rfl
 rw [<- p48,<- p32,<- p16];ring
theorem coeff_bitsPolyAux (k w i:ℕ) :
 (bitsPolyAux k w).coeff i=if i < k then (w / 2 ^ i) % 2 else 0:=by
 induction k generalizing w i with
 | zero => simp [bitsPolyAux]
 | succ k ih =>
  cases i with
  | zero => simp [bitsPolyAux]
  | succ i =>
   rw [bitsPolyAux,coeff_add,coeff_C,coeff_X_mul]
   simp only [Nat.succ_ne_zero,↓reduceIte,zero_add,ih,Nat.succ_lt_succ_iff,
    Nat.div_div_eq_div_mul,pow_succ']
def evBF:Polynomial ℕ →+* BF64:=Polynomial.eval₂RingHom (Nat.castRingHom BF64) (elt 2)
def basePolyNat:Polynomial ℕ:=Polynomial.X ^ 64+Polynomial.X ^ 4+Polynomial.X ^ 3+Polynomial.X+1
theorem coeff_bfToPoly (v:BitVec 64) (i:ℕ) :
 (BinaryField.toPoly v).coeff i=if h:i < 64 then (if v.getLsb ⟨i,h⟩ then 1 else 0) else 0:=by
 rw [BinaryField.toPoly,finsetSum_coeff]
 by_cases hi:i < 64
 ·rw [dif_pos hi,Finset.sum_eq_single ⟨i,hi⟩]
  ·split_ifs <;> simp
  ·intro j _ hji
   have hne:j.val ≠ i:=fun h => hji (Fin.ext h)
   split_ifs <;> simp [coeff_X_pow,hne.symm]
  ·intro h;exact absurd (Finset.mem_univ _) h
 ·rw [dif_neg hi]
  apply Finset.sum_eq_zero;intro j _
  have hne:j.val ≠ i:=fun h => hi (h ▸ j.isLt)
  split_ifs <;> simp [coeff_X_pow,hne.symm]
theorem toQuot_elt2:BF64.toQuot (elt 2)=AdjoinRoot.mk BF64.basePoly Polynomial.X:=by
 rw [BF64.toQuot,BF64.toPolyBF64]
 congr 1;ext i
 rw [coeff_bfToPoly,coeff_X]
 by_cases hi:i < 64
 ·rw [dif_pos hi]
  have hg:(elt 2).toBitVec.getLsb ⟨i,hi⟩=decide (i=1):=by
   have h : ∀ j:Fin 64,(elt 2).toBitVec.getLsb j=decide (j.val=1):=by decide
   exact h ⟨i,hi⟩
  rw [hg];split_ifs <;> simp_all
 ·rw [dif_neg hi,if_neg (by omega)]
theorem toQuot_evBF (p:Polynomial ℕ) :
 BF64.toQuot (evBF p)=AdjoinRoot.mk BF64.basePoly (p.map (Nat.castRingHom (ZMod 2))):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,BF64.toQuot_add,Polynomial.map_add,hp,hq]
 | monomial n c =>
  rw [<- C_mul_X_pow_eq_monomial]
  simp only [evBF,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,
   BF64.toQuot_mul,BF64.toQuot_npow,BF64.toQuot_natCast,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_pow,Polynomial.map_X,toQuot_elt2,eq_natCast,eval₂_natCast,Polynomial.map_natCast,map_natCast]
theorem evBF_bitsPoly (w:ℕ):evBF (bitsPoly w)=elt w:=by
 apply BF64.toQuot_injective
 rw [toQuot_evBF,BF64.toQuot,BF64.toPolyBF64]
 congr 1;ext i
 rw [Polynomial.coeff_map,bitsPoly,coeff_bitsPolyAux,coeff_bfToPoly]
 by_cases hi:i < 64
 ·rw [if_pos hi,dif_pos hi]
  have hg:(elt w).toBitVec.getLsb ⟨i,hi⟩=w.testBit i:=by
   change (BitVec.ofNat 64 w).getLsbD i=w.testBit i
   rw [BitVec.getLsbD_ofNat];simp [hi]
  rw [hg,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ i) with h | h <;> simp [h]
 ·rw [if_neg hi,dif_neg hi,map_zero]
theorem evBF_basePolyNat:evBF basePolyNat=0:=by
 apply BF64.toQuot_injective
 rw [toQuot_evBF,BF64.toQuot_zero]
 have h:basePolyNat.map (Nat.castRingHom (ZMod 2))=BF64.basePoly:=by
  simp [basePolyNat,BF64.basePoly]
 rw [h,AdjoinRoot.mk_self]
theorem evBF_two:evBF (Polynomial.C 2)=0:=by
 simp [evBF,CharTwo.two_eq_zero]
def polyOfWords:List ℕ->Polynomial (Polynomial ℕ)
 | [] => 0
 | w :: ws => Polynomial.C (bitsPoly w)+Polynomial.X*polyOfWords ws
def kronEval (Bx By:ℕ) (P:Polynomial (Polynomial ℕ)):ℕ:=
 P.eval₂ (Polynomial.evalRingHom Bx) By
theorem kronEval_add (Bx By:ℕ) (P Q:Polynomial (Polynomial ℕ)) :
 kronEval Bx By (P+Q)=kronEval Bx By P+kronEval Bx By Q:=by simp [kronEval,eval₂_add]
theorem kronEval_mul (Bx By:ℕ) (P Q:Polynomial (Polynomial ℕ)) :
 kronEval Bx By (P*Q)=kronEval Bx By P*kronEval Bx By Q:=by simp [kronEval,eval₂_mul]
theorem kronEval_polyOfWords (ws:List ℕ):kronEval B16 B2048 (polyOfWords ws)=wordsVal ws:=by
 induction ws with
 | nil => simp [polyOfWords,kronEval,wordsVal]
 | cons w ws ih =>
  simp only [polyOfWords,wordsVal,kronEval,eval₂_add,eval₂_C,eval₂_mul,eval₂_X] at ih ⊢
  rw [coe_evalRingHom,eval_bitsPoly,ih,mul_comm]
theorem eval2_polyOfWords {F:Type} [Field F] (η : BF64 →+* F) (ws:List ℕ) (y:F) :
 (polyOfWords ws).eval₂ (η.comp evBF) y=wordsEval η ws y:=by
 induction ws with
 | nil => simp [polyOfWords,wordsEval]
 | cons w ws ih =>
  simp only [polyOfWords,wordsEval,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,
   RingHom.comp_apply,evBF_bitsPoly,ih]
theorem coeff_polyOfWords (ws:List ℕ) (j:ℕ) :
 (polyOfWords ws).coeff j=if j < ws.length then bitsPoly (ws.getD j 0) else 0:=by
 induction ws generalizing j with
 | nil => simp [polyOfWords]
 | cons w ws ih =>
  cases j with
  | zero => simp [polyOfWords]
  | succ j => rw [polyOfWords,coeff_add,coeff_C,coeff_X_mul];simp [ih]
theorem eval1_inj (B:ℕ) (hB:1 < B) {p q:Polynomial ℕ}
 (hp : ∀ i,p.coeff i < B) (hq : ∀ i,q.coeff i < B) (heq:p.eval B=q.eval B):p=q:=by
 suffices ∀ n,p.natDegree ≤ n->q.natDegree ≤ n->p=q from
  this (max p.natDegree q.natDegree) (le_max_left _ _) (le_max_right _ _)
 intro n
 induction n generalizing p q with
 | zero =>
  intro dp dq
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dp),
   eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dq)] at heq ⊢
  simp only [eval_C] at heq;rw [heq]
 | succ n ih =>
  intro dp dq
  have hsplit (r:Polynomial ℕ):r=C (r.coeff 0)+X*r.divX:=by
   ext i;cases i with | zero => simp | succ i => simp [coeff_divX]
  have hev (r:Polynomial ℕ):r.eval B=r.coeff 0+B*r.divX.eval B:=by
   conv_lhs => rw [hsplit r];simp [eval_add,eval_mul,eval_C,eval_X]
  rw [hev p,hev q] at heq
  have hc0:p.coeff 0=q.coeff 0:=by
   have hm:=congrArg (· % B) heq
   rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hp 0),Nat.mod_eq_of_lt (hq 0)] at hm
   exact hm
  have hdiv:p.divX.eval B=q.divX.eval B:=by
   rw [hc0] at heq;exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel heq)
  have hdp:p.divX.natDegree<=n:=natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
   rw [coeff_divX];exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdq:q.divX.natDegree<=n:=natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
   rw [coeff_divX];exact coeff_eq_zero_of_natDegree_lt (by omega)
  have heq':=ih (fun i => by rw [coeff_divX];exact hp (i+1))
   (fun i => by rw [coeff_divX];exact hq (i+1)) hdiv hdp hdq
  rw [hsplit p,hsplit q,hc0,heq']
theorem eval1_lt (B K:ℕ) (hB:0 < B) {p:Polynomial ℕ}
 (hb : ∀ i,p.coeff i < B) (hd : ∀ i,K ≤ i->p.coeff i=0):p.eval B < B ^ K:=by
 induction K generalizing p with
 | zero =>
  have hp0:p=0:=by ext i;exact hd i (Nat.zero_le i)
  rw [hp0,eval_zero,pow_zero];omega
 | succ K ih =>
  have hsplit:p=C (p.coeff 0)+X*p.divX:=by
   ext i;cases i with | zero => simp | succ i => simp [coeff_divX]
  conv_lhs => rw [hsplit]
  simp only [eval_add,eval_mul,eval_C,eval_X]
  have hlt:=ih (p:=p.divX) (fun i => by rw [coeff_divX];exact hb (i+1))
   (fun i hi => by rw [coeff_divX];exact hd (i+1) (by omega))
  have hc0:=hb 0;rw [pow_succ']
  calc p.coeff 0+B*p.divX.eval B
   < B+B*p.divX.eval B:=Nat.add_lt_add_right hc0 _
   _=B*(p.divX.eval B+1):=by ring
   _<=B*B ^ K:=Nat.mul_le_mul_left B hlt
theorem kronEval_inj (Bx K:ℕ) (hBx:1 < Bx) (hK:0 < K) {P Q:Polynomial (Polynomial ℕ)}
 (hP : ∀ j i,(P.coeff j).coeff i < Bx/\(K ≤ i->(P.coeff j).coeff i=0))
 (hQ : ∀ j i,(Q.coeff j).coeff i < Bx/\(K ≤ i->(Q.coeff j).coeff i=0))
 (heq:kronEval Bx (Bx ^ K) P=kronEval Bx (Bx ^ K) Q):P=Q:=by
 have hBy:1 < Bx ^ K:=one_lt_pow₀ hBx (by omega)
 have hmap:=eval1_inj (Bx ^ K) hBy (p:=P.map (Polynomial.evalRingHom Bx)) (q:=Q.map (Polynomial.evalRingHom Bx))
  (fun j => by rw [Polynomial.coeff_map,coe_evalRingHom];exact eval1_lt Bx K (by omega) (fun i => (hP j i).1) (fun i hi => (hP j i).2 hi))
  (fun j => by rw [Polynomial.coeff_map,coe_evalRingHom];exact eval1_lt Bx K (by omega) (fun i => (hQ j i).1) (fun i hi => (hQ j i).2 hi))
  (by simpa only [kronEval,eval_map] using heq)
 apply Polynomial.ext;intro j
 have hj:=congrArg (fun R:Polynomial ℕ => R.coeff j) hmap
 simp only [Polynomial.coeff_map,coe_evalRingHom] at hj
 exact eval1_inj Bx hBx (fun i => (hP j i).1) (fun i => (hQ j i).1) hj
def unpack1D (B:ℕ) (hB:1 < B):ℕ->Polynomial ℕ
 | 0 => 0
 | n+1 => C ((n+1) % B)+X*unpack1D B hB ((n+1) / B)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) hB
theorem eval_unpack1D (B:ℕ) (hB:1 < B) (n:ℕ):(unpack1D B hB n).eval B=n:=by
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  cases n with
  | zero => simp [unpack1D]
  | succ n =>
   rw [unpack1D];simp only [eval_add,eval_C,eval_mul,eval_X]
   rw [ih _ (Nat.div_lt_self (Nat.succ_pos n) hB)]
   have:=Nat.mod_add_div (n+1) B;omega
theorem coeff_unpack1D (B:ℕ) (hB:1 < B) (n i:ℕ) :
 (unpack1D B hB n).coeff i=(n / B ^ i) % B:=by
 induction n using Nat.strong_induction_on generalizing i with
 | ind n ih =>
  cases n with
  | zero => simp [unpack1D]
  | succ n =>
   cases i with
   | zero => simp [unpack1D]
   | succ i =>
    rw [unpack1D,coeff_add,coeff_C,coeff_X_mul]
    simp only [Nat.succ_ne_zero,↓reduceIte,zero_add]
    rw [ih _ (Nat.div_lt_self (Nat.succ_pos n) hB),Nat.div_div_eq_div_mul,pow_succ']
def unpack2D (Bx By:ℕ) (hBx:1 < Bx) (hBy:1 < By):ℕ->Polynomial (Polynomial ℕ)
 | 0 => 0
 | n+1 => C (unpack1D Bx hBx ((n+1) % By))+X*unpack2D Bx By hBx hBy ((n+1) / By)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) hBy
theorem kronEval_unpack2D (Bx By:ℕ) (hBx:1 < Bx) (hBy:1 < By) (n:ℕ) :
 kronEval Bx By (unpack2D Bx By hBx hBy n)=n:=by
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  cases n with
  | zero => simp [unpack2D,kronEval]
  | succ n =>
   rw [unpack2D];simp only [kronEval,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,coe_evalRingHom]
   rw [eval_unpack1D];change (n+1) % By+By*kronEval Bx By (unpack2D Bx By hBx hBy ((n+1) / By))=n+1;rw [ih _ (Nat.div_lt_self (Nat.succ_pos n) hBy)]
   have:=Nat.mod_add_div (n+1) By;omega
theorem coeff_unpack2D (Bx K:ℕ) (hBx:1 < Bx) (hK:0 < K) (n j i:ℕ) :
 ((unpack2D Bx (Bx ^ K) hBx (one_lt_pow₀ hBx (by omega)) n).coeff j).coeff i=
  if i < K then (n / Bx ^ (K*j+i)) % Bx else 0:=by
 have hBy:1 < Bx ^ K:=one_lt_pow₀ hBx (by omega)
 induction n using Nat.strong_induction_on generalizing j with
 | ind n ih =>
  cases n with
  | zero => simp [unpack2D]
  | succ n =>
   cases j with
   | zero =>
    rw [unpack2D];simp only [coeff_add,coeff_C,↓reduceIte,mul_coeff_zero,coeff_X_zero,zero_mul,add_zero,coeff_unpack1D,mul_zero,zero_add]
    by_cases hi:i < K
    ·simp only [hi,↓reduceIte]
     have hk:Bx ^ K=Bx ^ i*(Bx*Bx ^ (K-1-i)):=by
      rw [<- mul_assoc,<- pow_succ,<- pow_add];congr 1;omega
     rw [hk,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
    ·simp only [hi,↓reduceIte]
     have hle:Bx ^ K<=Bx ^ i:=Nat.pow_le_pow_right (by omega) (by omega)
     have hlt:(n+1) % Bx ^ K < Bx ^ i:=(Nat.mod_lt _ (by positivity)).trans_le hle
     rw [Nat.div_eq_of_lt hlt,Nat.zero_mod]
   | succ j =>
    rw [unpack2D,coeff_add,coeff_C,coeff_X_mul]
    simp only [Nat.succ_ne_zero,↓reduceIte,zero_add]
    rw [ih _ (Nat.div_lt_self (Nat.succ_pos n) hBy),Nat.div_div_eq_div_mul]
    rw [show Bx ^ K*Bx ^ (K*j+i)=Bx ^ (K*(j+1)+i) by rw [<- pow_add];ring]
theorem pow2Block_eq (k:ℕ):pow2Block k=B16 ^ (2 ^ k):=by
 induction k with
 | zero => simp [pow2Block]
 | succ k ih => simp only [pow2Block,ih,<- pow_add,pow_succ,mul_two]
theorem onesPow_eq (k:ℕ):onesPow k=∑ m ∈ Finset.range (2 ^ k),B16 ^ m:=by
 induction k with
 | zero => simp [onesPow]
 | succ k ih =>
  simp only [onesPow,ih,pow2Block_eq,pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro m _;rw [pow_add,mul_comm]
theorem testBit_add_mul_two_pow (a b k pos:ℕ) (ha:a < 2 ^ k) :
 (a+2 ^ k*b).testBit pos=if pos < k then a.testBit pos else b.testBit (pos-k):=by
 by_cases hp:pos < k
 ·rw [if_pos hp,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  have hsplit:2 ^ k=2 ^ pos*(2*2 ^ (k-1-pos)):=by
   rw [<- mul_assoc,<- pow_succ,<- pow_add];congr 1;omega
  rw [hsplit,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
   show 2*2 ^ (k-1-pos)*b=2*(2 ^ (k-1-pos)*b) by ring,
   Nat.add_mul_mod_self_left]
 ·rw [if_neg hp,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  have hsplit:2 ^ pos=2 ^ k*2 ^ (pos-k):=by rw [<- pow_add];congr 1;omega
  rw [hsplit,<- Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
   Nat.div_eq_of_lt ha,zero_add]
theorem mask0xc001_testBit (k m b:ℕ) (hm:m < 2 ^ k) (hb:b < 16) :
 (0xc001*onesPow k).testBit (16*m+b)=decide (b=0\/b=14\/b=15):=by
 induction k generalizing m with
 | zero =>
  have hm0:m=0:=by omega
  subst hm0;simp only [onesPow,mul_one,mul_zero,zero_add]
  interval_cases b <;> decide
 | succ k ih =>
  have hpow:pow2Block k=2 ^ (16*2 ^ k):=by rw [pow2Block_eq,B16,<- pow_mul]
  have hlt:0xc001*onesPow k < 2 ^ (16*2 ^ k):=by
   rw [onesPow_eq]
   have h1 : ∀ N,0xc001 * ∑ i ∈ Finset.range N,B16 ^ i < B16 ^ N:=by
    intro N;induction N with
    | zero => simp
    | succ N ihN =>
     rw [Finset.sum_range_succ,mul_add,pow_succ]
     have hB:B16=65536:=by decide
     calc 0xc001 * ∑ i ∈ Finset.range N,B16 ^ i+0xc001*B16 ^ N
      < B16 ^ N+0xc001*B16 ^ N:=Nat.add_lt_add_right ihN _
      _=(1+0xc001)*B16 ^ N:=by ring
      _<=B16*B16 ^ N:=Nat.mul_le_mul_right _ (by rw [hB];decide)
      _=B16 ^ N*B16:=mul_comm _ _
   have h2:=h1 (2 ^ k)
   rw [B16,<- pow_mul] at h2;exact h2
  rw [onesPow,mul_add,hpow,<- mul_assoc,mul_comm _ (2 ^ (16*2 ^ k)),
   testBit_add_mul_two_pow _ _ _ _ hlt]
  by_cases hml:m < 2 ^ k
  ·have h1:16*m+b < 16*2 ^ k:=by omega
   simp [h1,ih m hml]
  ·have h1 : ¬ 16*m+b < 16*2 ^ k:=by omega
   simp only [h1,↓reduceIte]
   have hsub:16*m+b-16*2 ^ k=16*(m-2 ^ k)+b:=by omega
   rw [hsub];exact ih (m-2 ^ k) (by rw [pow_succ,mul_two] at hm;omega)
def onesPoly:Polynomial (Polynomial ℕ):=
 ∑ j ∈ Finset.range 512,Polynomial.X ^ j*Polynomial.C (∑ i ∈ Finset.range 128,Polynomial.X ^ i)
theorem kronEval_onesPoly:kronEval B16 B2048 onesPoly=onesPow 16:=by
 rw [onesPoly,kronEval,<- coe_eval₂RingHom,map_sum]
 simp only [coe_eval₂RingHom,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,coe_evalRingHom]
 have hev:(∑ i ∈ Finset.range 128,(X:Polynomial ℕ) ^ i).eval B16=∑ i ∈ Finset.range 128,B16 ^ i:=by
  rw [<- coe_evalRingHom,map_sum];simp [eval_pow,eval_X]
 simp_rw [hev]
 rw [onesPow_eq,B2048_eq]
 have h512:(2:ℕ) ^ 16=512*128:=by decide
 rw [h512]
 have hsplit : ∀ a b,∑ m ∈ Finset.range (a*b),B16 ^ m=
  ∑ j ∈ Finset.range a,(B16 ^ b) ^ j * ∑ i ∈ Finset.range b,B16 ^ i:=by
  intro a b;induction a with
  | zero => simp
  | succ a ih =>
   rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih,Finset.mul_sum]
   congr 1;apply Finset.sum_congr rfl;intro i _;rw [<- pow_mul,<- pow_add,mul_comm b a]
 exact (hsplit 512 128).symm
theorem coeff_onesPoly (j i:ℕ) :
 ((onesPoly.coeff j).coeff i)=if j < 512/\i < 128 then 1 else 0:=by
 rw [onesPoly,finsetSum_coeff]
 have hterm : ∀ x,((X ^ x*C (∑ i ∈ Finset.range 128,X ^ i):Polynomial (Polynomial ℕ)).coeff j)=
  if x=j then ∑ i ∈ Finset.range 128,X ^ i else 0:=by
  intro x;rw [mul_comm (X ^ x:Polynomial (Polynomial ℕ)),coeff_C_mul_X_pow];by_cases h:x=j <;> simp [h,Ne.symm]
 simp_rw [hterm]
 rw [Finset.sum_ite_eq']
 by_cases hj:j < 512
 ·rw [if_pos (Finset.mem_range.mpr hj),finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hi:i < 128
  ·rw [if_pos (Finset.mem_range.mpr hi)];simp [hj,hi]
  ·rw [if_neg (by simp [hi])];simp [hj,hi]
 ·rw [if_neg (by simp [hj]),coeff_zero];simp [hj]
theorem bitsPoly_bound (w i:ℕ):(bitsPoly w).coeff i<=1/\(64<=i->(bitsPoly w).coeff i=0):=by
 simp only [bitsPoly,coeff_bitsPolyAux]
 split_ifs with h
 ·exact ⟨by omega,fun h2 => by omega⟩
 ·exact ⟨by omega,fun _ => rfl⟩
theorem prod_words_bound (A B:List ℕ) (j i:ℕ) :
 (((polyOfWords A*polyOfWords B).coeff j).coeff i)<=min A.length B.length*64/\
 (128<=i->(((polyOfWords A*polyOfWords B).coeff j).coeff i)=0):=by
 rw [coeff_mul,finsetSum_coeff]
 have hterm (p:ℕ × ℕ):(((polyOfWords A).coeff p.1*(polyOfWords B).coeff p.2).coeff i)<=
  (if p.1 < A.length/\p.2 < B.length then 64 else 0)/\
  (128<=i->(((polyOfWords A).coeff p.1*(polyOfWords B).coeff p.2).coeff i)=0):=by
  rw [coeff_polyOfWords,coeff_polyOfWords]
  by_cases h1:p.1 < A.length
  ·by_cases h2:p.2 < B.length
   ·simp only [h1,h2,and_self,↓reduceIte,coeff_mul]
    constructor
    ·calc
      ∑ x ∈ Finset.antidiagonal i,(bitsPoly (A.getD p.1 0)).coeff x.1*(bitsPoly (B.getD p.2 0)).coeff x.2
      <=∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < 64),1:=by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum;intro x _
        have b1:=bitsPoly_bound (A.getD p.1 0) x.1
        have b2:=bitsPoly_bound (B.getD p.2 0) x.2
        by_cases hx:x.1 < 64
        ·rw [if_pos hx];exact Nat.mul_le_mul b1.1 b2.1
        ·rw [if_neg hx,b1.2 (by omega),zero_mul]
      _<=64:=by
        simp only [Finset.sum_const,smul_eq_mul,mul_one]
        have hinj:((Finset.antidiagonal i).filter (fun x => x.1 < 64)).card<=(Finset.range 64).card:=
         Finset.card_le_card_of_injOn Prod.fst (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun x hx y hy hxy => by
           have h1':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
           have h2':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
           exact Prod.ext hxy (by omega))
        simpa using hinj
    ·intro hi;apply Finset.sum_eq_zero;intro x hx
     have hsum:=Finset.mem_antidiagonal.mp hx
     have b1:=bitsPoly_bound (A.getD p.1 0) x.1
     have b2:=bitsPoly_bound (B.getD p.2 0) x.2
     by_cases hx1:64<=x.1
     ·rw [b1.2 hx1,zero_mul]
     ·rw [b2.2 (by omega),mul_zero]
   ·simp [h1,h2]
  ·simp [h1]
 constructor
 ·calc
   ∑ x ∈ Finset.antidiagonal j,((polyOfWords A).coeff x.1*(polyOfWords B).coeff x.2).coeff i
   <=∑ x ∈ (Finset.antidiagonal j).filter (fun x => x.1 < A.length/\x.2 < B.length),64:=by
     rw [Finset.sum_filter]
     apply Finset.sum_le_sum;intro x _;exact (hterm x).1
   _<=min A.length B.length*64:=by
     simp only [Finset.sum_const,smul_eq_mul]
     apply Nat.mul_le_mul_right
     rcases Nat.le_total A.length B.length with hle | hle
     ·rw [min_eq_left hle]
      have hinj:((Finset.antidiagonal j).filter (fun x => x.1 < A.length/\x.2 < B.length)).card<=(Finset.range A.length).card:=
       Finset.card_le_card_of_injOn Prod.fst (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1)
        (fun x hx y hy hxy => by
         have h1':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
         have h2':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
         exact Prod.ext hxy (by omega))
      simpa using hinj
     ·rw [min_eq_right hle]
      have hinj:((Finset.antidiagonal j).filter (fun x => x.1 < A.length/\x.2 < B.length)).card<=(Finset.range B.length).card:=
       Finset.card_le_card_of_injOn Prod.snd (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2)
        (fun x hx y hy hxy => by
         have h1':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
         have h2':=Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
         exact Prod.ext (by omega) hxy)
      simpa using hinj
 ·intro hi;apply Finset.sum_eq_zero;intro x _;exact (hterm x).2 hi
theorem base_mul_words_bound (Qb:List ℕ) (j i:ℕ) :
 (((C basePolyNat*polyOfWords Qb).coeff j).coeff i)<=5/\
 (128<=i->(((C basePolyNat*polyOfWords Qb).coeff j).coeff i)=0):=by
 rw [coeff_C_mul,coeff_polyOfWords]
 split_ifs with hj
 ·set p:=bitsPoly (Qb.getD j 0)
  have hmul:basePolyNat*p=X ^ 64*p+X ^ 4*p+X ^ 3*p+X ^ 1*p+p:=by
   unfold basePolyNat;ring
  rw [hmul]
  simp only [coeff_add,coeff_X_pow_mul']
  have hb (k:ℕ):(if k<=i then p.coeff (i-k) else 0)<=1/\
   (64+k<=i->(if k<=i then p.coeff (i-k) else 0)=0):=by
   split_ifs with hki
   ·exact ⟨(bitsPoly_bound _ _).1,fun h => (bitsPoly_bound _ _).2 (by omega)⟩
   ·exact ⟨by omega,fun _ => rfl⟩
  have b64:=hb 64;have b4:=hb 4;have b3:=hb 3;have b1:=hb 1
  have b0:p.coeff i<=1/\(64<=i->p.coeff i=0):=bitsPoly_bound _ _
  constructor
  ·omega
  ·intro hi;rw [b64.2 (by omega),b4.2 (by omega),b3.2 (by omega),b1.2 (by omega),b0.2 (by omega)]
 ·simp
theorem lt_pow13_of_bits (v:ℕ) (hv:v < 2 ^ 16)
 (b13:v.testBit 13=false) (b14:v.testBit 14=false) (b15:v.testBit 15=false) :
 v < 2 ^ 13:=by
 have h1:v / 2 ^ 13 < 8:=by omega
 have hq:v / 2 ^ 13=0:=by
  have t0:(v / 2 ^ 13) % 2=0:=by
   rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at b13;omega
  have t1:(v / 2 ^ 14) % 2=0:=by
   rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at b14;omega
  have t2:(v / 2 ^ 15) % 2=0:=by
   rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at b15;omega
  omega
 omega
theorem brp_lane_lt (k d m:ℕ) (hdlt:d < pow2Block k)
 (hmask:d &&& (0xc001*onesPow k)=0) :
 (d / 2) / B16 ^ m % B16 < 2 ^ 13:=by
 have hd_bit_zero (pos:ℕ) (hpos:pos < 16*2 ^ k)
  (hb:pos % 16=0\/pos % 16=14\/pos % 16=15):d.testBit pos=false:=by
  have ht:=congrArg (fun x => x.testBit pos) hmask
  rw [Nat.testBit_and,Nat.zero_testBit] at ht
  have hm:(0xc001*onesPow k).testBit pos=true:=by
   have h1:=mask0xc001_testBit k (pos / 16) (pos % 16) (by omega) (by omega)
   rw [show 16*(pos / 16)+pos % 16=pos by omega] at h1
   rw [h1];simp [hb]
  rw [hm,Bool.and_true] at ht;exact ht
 have hpowk:pow2Block k=2 ^ (16*2 ^ k):=by rw [pow2Block_eq,B16,<- pow_mul]
 have hlt_d:d < 2 ^ (16*2 ^ k):=hpowk ▸ hdlt
 have hbit_rp (j:ℕ) (hj:j < 16):((d / 2) / B16 ^ m % B16).testBit j=d.testBit (16*m+j+1):=by
  rw [show (B16:ℕ)=2 ^ 16 from rfl,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
   <- pow_mul,Nat.testBit_div_two_pow]
  have h1:d / 2=d / 2 ^ 1:=by simp
  rw [h1,Nat.testBit_div_two_pow];congr 1;omega
 apply lt_pow13_of_bits ((d / 2) / B16 ^ m % B16) (by have:=Nat.mod_lt ((d / 2) / B16 ^ m) (show 0 < B16 by rw [B16];decide);rwa [B16] at this)
 ·rw [hbit_rp 13 (by decide)]
  by_cases hm:m < 2 ^ k
  ·exact hd_bit_zero (16*m+14) (by omega) (Or.inr (Or.inl (by omega)))
  ·exact Nat.testBit_eq_false_of_lt (hlt_d.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
 ·rw [hbit_rp 14 (by decide)]
  by_cases hm:m < 2 ^ k
  ·exact hd_bit_zero (16*m+15) (by omega) (Or.inr (Or.inr (by omega)))
  ·exact Nat.testBit_eq_false_of_lt (hlt_d.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
 ·rw [hbit_rp 15 (by decide)]
  by_cases hm:m+1 < 2 ^ k
  ·exact hd_bit_zero (16*(m+1)) (by omega) (Or.inl (by omega))
  ·exact Nat.testBit_eq_false_of_lt (hlt_d.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem hd_even_of_mask (k d:ℕ) (hmask:d &&& (0xc001*onesPow k)=0):d % 2=0:=by
 have ht:=congrArg (fun x => x.testBit 0) hmask
 rw [Nat.testBit_and,Nat.zero_testBit] at ht
 have hm:(0xc001*onesPow k).testBit 0=true:=by
  have h1:=mask0xc001_testBit k 0 0 (by positivity) (by decide)
  rw [mul_zero,zero_add] at h1;exact h1
 rw [hm,Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,
  decide_eq_false_iff_not] at ht
 omega
theorem kron3_poly_eq_core (k:ℕ) (hk:kronEval B16 B2048 onesPoly=onesPow k)
 (A1 B1 A2 B2 A3 B3 Tgt Qb:List ℕ)
 (hsum:(min A1.length B1.length+min A2.length B2.length+min A3.length B3.length)*64+8 < B16)
 (hchk:checkKron3Core k
  (wordsVal A1*wordsVal B1+wordsVal A2*wordsVal B2+wordsVal A3*wordsVal B3+8*onesPow k)
  (wordsVal Tgt+nBase*wordsVal Qb)=true) :
 ∃ Rp:Polynomial (Polynomial ℕ),
  polyOfWords A1*polyOfWords B1+polyOfWords A2*polyOfWords B2 +
  polyOfWords A3*polyOfWords B3+C (C 8)*onesPoly=
  polyOfWords Tgt+C basePolyNat*polyOfWords Qb+C (C 2)*Rp:=by
 obtain ⟨hrle,hdlt,hmask⟩:=checkKron3Core_spec k _ _ hchk
 generalize hlhs_def:wordsVal A1*wordsVal B1+wordsVal A2*wordsVal B2+wordsVal A3*wordsVal B3+8*onesPow k=lhs at hrle hdlt hmask
 generalize hrhs_def:wordsVal Tgt+nBase*wordsVal Qb=rhs at hrle hdlt hmask
 have hB16:1 < B16:=by rw [B16];decide
 have hd_even:(lhs-rhs) % 2=0:=hd_even_of_mask k (lhs-rhs) hmask
 have hEqNat:lhs=rhs+2 * ((lhs - rhs) / 2):=by clear * - hrle hd_even;omega
 let Rp:=unpack2D B16 (B16 ^ 128) hB16 (one_lt_pow₀ hB16 (by decide)) ((lhs-rhs) / 2)
 refine ⟨Rp,?_⟩
 apply kronEval_inj B16 128 hB16 (by decide)
 ·intro j i
  have b1:=prod_words_bound A1 B1 j i
  have b2:=prod_words_bound A2 B2 j i
  have b3:=prod_words_bound A3 B3 j i
  have bo:=coeff_onesPoly j i
  have h8:(((C (C 8)*onesPoly).coeff j).coeff i)=8*(onesPoly.coeff j).coeff i:=by
   rw [coeff_C_mul,coeff_C_mul]
  simp only [coeff_add];rw [h8,bo]
  constructor
  ·clear * - hsum b1 b2 b3;split_ifs <;> omega
  ·intro hi;rw [b1.2 hi,b2.2 hi,b3.2 hi];clear * - hi;split_ifs <;> omega
 ·intro j i
  have bt:((polyOfWords Tgt).coeff j).coeff i<=1/\(128<=i->((polyOfWords Tgt).coeff j).coeff i=0):=by
   rw [coeff_polyOfWords];split_ifs
   ·exact ⟨(bitsPoly_bound _ _).1,fun h => (bitsPoly_bound _ _).2 (by clear * - h;omega)⟩
   ·simp
  have bq:=base_mul_words_bound Qb j i
  have brp:(Rp.coeff j).coeff i < 2 ^ 13/\(128<=i->(Rp.coeff j).coeff i=0):=by
   change ((unpack2D B16 (B16 ^ 128) hB16 (one_lt_pow₀ hB16 (by decide)) ((lhs-rhs) / 2)).coeff j).coeff i < 2 ^ 13/\
    (128<=i->((unpack2D B16 (B16 ^ 128) hB16 (one_lt_pow₀ hB16 (by decide)) ((lhs-rhs) / 2)).coeff j).coeff i=0)
   rw [coeff_unpack2D B16 128 hB16 (by decide) ((lhs-rhs) / 2) j i]
   by_cases hi:i < 128
   ·rw [if_pos hi];exact ⟨brp_lane_lt k (lhs-rhs) (128*j+i) hdlt hmask,fun h => absurd (lt_of_lt_of_le hi h) (lt_irrefl _)⟩
   ·rw [if_neg hi];exact ⟨by decide,fun _ => rfl⟩
  have h2rp:(((C (C 2)*Rp).coeff j).coeff i)=2*(Rp.coeff j).coeff i:=by
   rw [coeff_C_mul,coeff_C_mul]
  simp only [coeff_add];rw [h2rp]
  constructor
  ·have hB:B16=65536:=by decide
   have h1:=bt.1;have h2:=bq.1;have h3:=brp.1
   clear * - hB h1 h2 h3;omega
  ·intro hi;rw [bt.2 hi,bq.2 hi,brp.2 hi]
 ·have hbase:basePolyNat.eval B16=nBase:=by
   simp only [basePolyNat,nBase,eval_add,eval_pow,eval_X,eval_one]
   have p3:B16 ^ 3=B48:=by rw [B16,B48,<- pow_mul]
   have p4:B16 ^ 4=B64:=by rw [B16,B64,<- pow_mul]
   have p64:B16 ^ 64=B1024:=by rw [B16,hB1024,<- pow_mul]
   rw [p3,p4,p64];abel
  have hkron_lhs:kronEval B16 (B16 ^ 128) (polyOfWords A1*polyOfWords B1+polyOfWords A2*polyOfWords B2 +
   polyOfWords A3*polyOfWords B3+C (C 8)*onesPoly)=lhs:=by
   rw [<- B2048_eq]
   simp only [kronEval_add,kronEval_mul,kronEval_polyOfWords,hk]
   have hc8:kronEval B16 B2048 (C (C 8))=8:=by rw [kronEval,eval₂_C,coe_evalRingHom,eval_C]
   rw [hc8,hlhs_def]
  have hkron_rhs:kronEval B16 (B16 ^ 128) (polyOfWords Tgt+C basePolyNat*polyOfWords Qb+C (C 2)*Rp)=rhs+2*((lhs-rhs) / 2):=by
   have hrp_ev:kronEval B16 (B16 ^ 128) Rp=(lhs-rhs) / 2:=
    kronEval_unpack2D B16 (B16 ^ 128) hB16 (one_lt_pow₀ hB16 (by decide)) ((lhs-rhs) / 2)
   rw [kronEval_add,kronEval_add,kronEval_mul,kronEval_mul,hrp_ev,<- B2048_eq,kronEval_polyOfWords,kronEval_polyOfWords]
   have hcb:kronEval B16 B2048 (C basePolyNat)=nBase:=by rw [kronEval,eval₂_C,coe_evalRingHom,hbase]
   have hc2:kronEval B16 B2048 (C (C 2))=2:=by rw [kronEval,eval₂_C,coe_evalRingHom,eval_C]
   rw [hcb,hc2,hrhs_def]
  rw [hkron_lhs,hkron_rhs];exact hEqNat
theorem kron3_poly_eq (A1 B1 A2 B2 A3 B3 Tgt Qb:List ℕ)
 (hsum:(min A1.length B1.length+min A2.length B2.length+min A3.length B3.length)*64+8 < B16)
 (hchk:checkKron3 A1 B1 A2 B2 A3 B3 Tgt Qb=true) :
 ∃ Rp:Polynomial (Polynomial ℕ),
  polyOfWords A1*polyOfWords B1+polyOfWords A2*polyOfWords B2 +
  polyOfWords A3*polyOfWords B3+C (C 8)*onesPoly=
  polyOfWords Tgt+C basePolyNat*polyOfWords Qb+C (C 2)*Rp:=
 kron3_poly_eq_core 16 kronEval_onesPoly A1 B1 A2 B2 A3 B3 Tgt Qb hsum hchk
theorem kron3_eval {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F)
 (A1 B1 A2 B2 A3 B3 Tgt Qb:List ℕ)
 (hsum:(min A1.length B1.length+min A2.length B2.length+min A3.length B3.length)*64+8 < B16)
 (hchk:checkKron3 A1 B1 A2 B2 A3 B3 Tgt Qb=true) :
 wordsEval η A1 y*wordsEval η B1 y+wordsEval η A2 y*wordsEval η B2 y +
 wordsEval η A3 y*wordsEval η B3 y=wordsEval η Tgt y:=by
 obtain ⟨Rp,hEq⟩:=kron3_poly_eq A1 B1 A2 B2 A3 B3 Tgt Qb hsum hchk
 let φ:=Polynomial.eval₂RingHom (η.comp evBF) y
 have h:=congrArg φ hEq
 simp only [φ,map_add,map_mul,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,
  eval2_polyOfWords,evBF_basePolyNat,evBF_two,map_zero,zero_mul,add_zero] at h
 have h8:evBF (C 8)=0:=by
  rw [show (C 8:Polynomial ℕ)=C 2*C 4 by rw [<- map_mul],map_mul,evBF_two,zero_mul]
 rw [h8,map_zero,zero_mul,add_zero] at h
 exact h
private def wGT:List ℕ:=[0x2312fb4e54ba887e,0x12c2542803aeb57c,0xbee1b3f3b50da2d5,0x1341ff9970da57a0]
private def wG1:List ℕ:=[0x12c2542803aeb57c,0x0,0x1341ff9970da57a0]
private def wGTT5:List ℕ:=[0xab8e7da59668034e,0x79380593387f91f2,0x99d12cd0e5576552,0xd6ea091cfb8f1c49]
private def wG1sq:List ℕ:=[0x1b6e3439efa17f90,0x0,0x0,0x0,0xe76e158111499db]
private def wK2c1:List ℕ:=[0xb3cd271be7f05ef9,0x42e04abb8a2ed2c7,0x2e00868fc0d8ca3c,0x7c24a4ff2284b166]
private def wc1R1:List ℕ:=[0xff38fe370c4f791,0xf8c3c7b6bfc5b569,0xdb9aa4df8cd2a378,0x8e0bca0f34d3bdc7]
private def wP1c1:List ℕ:=[0x461f273a6ccc86f6,0x50f50ba63ea6a6e4,0xbdc9a2c9fdc98c3a,0x6f2ed57617bab97b]
private def wP2c1:List ℕ:=[0xea88de69e97a5a72,0xa1d1ea7c8cba526a,0x5e3a40f3fd7528e2,0x3ed0f075e3cdc9d9,0xcecea668e9ffbdaa,0x77609a0c59a30a55,0xe033f707960efc05,0x7596b1741c7c7bc]
private def wU1c1:List ℕ:=[0xbc59596c0e5a550c,0xb317fcae59a61fef,0x92599286316e6a9a,0x5657fcbeac594252,0xe8d98ba12f88bd01,0x69e1f8f8295eabe5,0x329665457291fad]
private def wV1c1:List ℕ:=[0x9e5420231e293c28,0xb67f2312297cd5fe,0x12615d03bd1c6203]
private def wV4_4_GTT5:List ℕ:=[0x4fc4098c695a5e9f,0xf2de5de65fc41dd5,0x3f786b91858980b7,0x1b763fec55289b5a]
private def wV3_4_GTT5:List ℕ:=[0x2148dc028abce1c1,0xabfd32d03d0ed473,0xdf00e96563ebbc7f,0x7360b4f88996c67a]
private def wV4_4_K2:List ℕ:=[0xa299827314b20d4f,0x36e8ec657c0d1353,0x6aa956db7c6ed658,0x6197c7b7cb773248]
private def ws16_4:List ℕ:=[0xeba5d35dc068bda5,0x0,0xc49b649540ac8e68,0x0,0x89cd7a0e7f667a5e,0x0,0x3f9e5af9078b0c70]
private def ws16_8:List ℕ:=[0x4ab1b9ec2e27e83b,0x0,0x0,0x0,0x61b699e69de2ceaa,0x0,0x0,0x0,0xd389637ed4e81612,0x0,0x0,0x0,0x70149c58adfb14db]
private def ws8_4:List ℕ:=[0x66dd4546b7204653,0x23ffbcd07fd7a578,0xfe04cbe7e973fe04,0x67befb6a6aaabf2e,0xd2d3d3218d6b4479,0xd4e169bb16714afb,0xe0e2f731047b865f,0x36f58a5d6ce29a5d]
private def ws8_8:List ℕ:=[0x98ce686aa1bea0c2,0x0,0x79255114f4667e40,0x0,0x545d14b223e41d96,0x0,0xc985f45f44e3dee3,0x0,0x2b3a7f357b67791b,0x0,0x6ba3091bca99e4b3,0x0,0x1c17092e46d3660f,0x0,0x628b52a987e9bd3a]
private def wK3:List ℕ:=[0x7785e9a66c937fc2,0x3ee45b0a152931d,0x921104df74b83454,0xc9e05ace644bd85c]
private def wK3_2:List ℕ:=[0xd29180a90f88fdc3,0x0,0x44710a19f0a8b651,0x0,0xce7c5e5b04a77d4d,0x0,0x62cc0c44fceb660d]
private def wK3_4:List ℕ:=[0x6b3f9b5d9557fa9f,0x0,0x0,0x0,0xe4b1835b43b80cc1,0x0,0x0,0x0,0x770d8464b94cbda7,0x0,0x0,0x0,0x893b23351365b1fa]
private def wG1_4:List ℕ:=[0x49e39f1d63e530db,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x61cc7cb5d5bfc85]
private def ws4_8:List ℕ:=[0x36d1a39e35c8427,0xc2579ff20b0fdc55,0xaa0c7466abbab83,0xacdcef500c113e7d,0x1b1f3e3a22811c8,0x6d84aea5959cc597,0xd5f4477c12fd3d33,0x58477931b327ccac,0xe8f9ced42323a878,0x32204e2cf371c3ac,0x3c015650042e9345,0x70eee5183287e5e7,0x19744f4f14eef655,0x2fb7b10b726d5098,0xfa6bb6a096874a7d,0x11d07a6f2f8feb2b]
private def wK2_4:List ℕ:=[0xb2be4e81acc44a39,0x51e4b7a2877cb8ae,0xbc1761498d1f2d3c,0x4ff1fa8b4eedbdfb]
private def wK2_2:List ℕ:=[0xf33ae00da75ec500,0x0,0xeb0908e6f381e823,0x0,0xf0211b93d84bb3d1,0x0,0xa754534d44fb93e9]
private def wK2_4sq:List ℕ:=[0x436260ff4c11072a,0x0,0x0,0x0,0x4fb246da52871998,0x0,0x0,0x0,0x56407c5e58b48a37,0x0,0x0,0x0,0xbdd6fff4ea73e370]
private def wK2_8:List ℕ:=[0xa026dd6cdc120458,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa605f778b09a2cf7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbb9df5118035a912,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe4287fde540513ea]
private def wG1_8:List ℕ:=[0xa2d94860d9074d35,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x108d0d32249036a6]
private def ws2_16:List ℕ:=[0x1e45f2a3ea670695,0x4e55bb2b6596bbfb,0x992a24804f62b4b,0x8ee112744038c140,0x8fd4292ac9f635d4,0x665ad609d61bd6db,0x6771b40b9ccdadf1,0xfef6d6468892c10b,0xcec3a9162303d43,0x604a39fbd539b0bb,0x66c08fd4cf57bed4,0xccff6147ce5e3aa4,0x5b81d617c1cc8800,0xdd80fce2a4938c8f,0x95c479bbe9e24ef3,0x3bfeb9e758d5ff42,0x952edbf850cdcecf,0x164da33f4c956915,0xe994269bfad90632,0x25a523f9851e8d1b,0xdc27513f87b532d,0x998148e5ca94d359,0x67d0814770eed81c,0xc83f063b28e3e678,0xcad37c30bb5d2042,0x83289a3df7bcbbdf,0x83fbc934faebbb42,0x80c53d08b632cfbb,0x9207ec0f99081a9f,0x7f000ae119fca424,0x3380e21e3e2bbe6,0x2f97a7f6330c97ff]
private def wD8:List ℕ:=[0xf09e28e2c5faa6dc,0xa7fd6d142fba302a,0x661aba6094de2f9b,0x2179ddfa1ca691a6,0x1f047c0009621b3,0xf69cc47d30c49619,0x6941d0ac6373e85c,0xc70c8dda5553d6db,0x11eb751ca6fd1033,0x17be26f94151d3ae,0x4878320686b55883,0xd6e43e24c78dbc7d,0x62b2b1ae432e284,0x3cf6ca4eea94854f,0x47fbf40d0710f4c,0xb9dc96f0bfb985af]
private def wB8:List ℕ:=[0x89ff967df263a89c,0xc61c8ffeb980144,0xab3ec6017b9563e5,0xf71c8f7f4007aab9,0xd14b380aae3717e3,0xa4fcd924e728a4b,0x29732843c3e52d13,0xa450d71577d12e5d,0x21c404571766afe5,0x64eca969d1cd299c,0x8e5b64a559c8d52a,0x9a165b6f41fbabee,0xfed550129ac1971e,0xb612c5f9b0c448ae,0x64cb2c359700a373,0xedc7c7332d9cd4b5]
private def wZ8:List ℕ:=[0x86bfc698d22a12cb,0x84e86f88264ef070,0xbb16a04637217508,0x18af7d238e057e5c,0xf5cdd1b88f949319,0x36d6209b61931f47,0xc0d7fd6869c83890,0x631889688becc1ed,0xcc46a9ec2c9eceb0,0x4b62f4fed63ebcaf,0x74d5ba6e1683f3a9,0xde3c281cd54ff755,0xfcbfbcc48e7bdad1,0x1e39067e4dcd6c90,0xbc4b6d651faf7589,0xdabd2927ec81b0f5]
private def wD8_2:List ℕ:=[0x571789582ed34d7d,0x0,0xa995452ede6b1eae,0x0,0x9ccc4cfeb5f89d5e,0x0,0x6d4a85c82d6d45b8,0x0,0x1c4615b5c13505,0x0,0x3da8c6730a5c16b,0x0,0xcedfa5193f46ba3b,0x0,0x60d6167396783ca8,0x0,0x5f084fe7c7ab1975,0x0,0xac0a11d3cde458f,0x0,0xf6d584d1662c41c2,0x0,0x3ace5de1354c78a0,0x0,0x55cc6fb33eb35dbc,0x0,0x243347cb36bca749,0x0,0x50b1d500b053a050,0x0,0xf48929379aca430f]
private def wD8_3:List ℕ:=[0xd1f782f68c1e8030,0x23035b32da7c3011,0xb4806c5d36652e86,0xed0e612ce5100ae9,0x692a27e26d38b588,0xd4f6863d7db21d5d,0xff6acffd89c52459,0x5fc148e15bad9c3e,0x2ac06be9003d65ed,0x1627560803f5e213,0x4053ec5e03756dea,0x8931d4963b33e9f5,0x7d343007d99e58c3,0x650fafa3801dd376,0x90541a8e166b9cb8,0x4a4eabe30c01d92e,0x12fba4f4b1f9c325,0xaff4c61185e21db3,0x67ae732ae0b5aee4,0x6e7b88e92aae1df9,0x59c8f7d485bd639a,0xc2ffa138c147b5d7,0x6db697ce5aa7d7c7,0xb30e1e3cd04a247a,0x8e424d6433ef3bc8,0x647b7e8f6b960409,0xf2a62920ad016cd0,0x553518c9dbd146ce,0xf80c1cfebbaf4f84,0x1290314401421c0,0x4d67018fe9712335,0xb5cf2c8186d1062d,0xcb756e3f5623d30,0x745bac52926f7cd5,0x69fa435eb53f0ef6,0x9a90230c104eb7cf,0x4ba25edb5d8cf60d,0x88dc8784dac45188,0xf92edeb51b20aba8,0x7ce499da534756e1,0x74b264ce30c7beb,0xdf9becf9e46c07d3,0xddb494016586a30f,0x77f046a9642d046e,0x20ec4f58d90a6bc2,0x301b881d5b54d56d]
private def wB8_2:List ℕ:=[0x93d814049e9d8161,0x0,0x53349d5c76c61017,0x0,0xbff2310a65d95450,0x0,0x16c71c6383428507,0x0,0x2f4eb3a270d552e8,0x0,0x16f9a2043729cb29,0x0,0x3adf93666e90b172,0x0,0xb8a4fa066e930ba0,0x0,0x6d0965a445e4fed6,0x0,0x8cb64b27ae9b9b90,0x0,0xd65cfdf68ca7a9b5,0x0,0xcdad4f98e9f38f09,0x0,0x415f3aabea151a79,0x0,0xf3dc4b7b61ec45d5,0x0,0x9ca276b72f7563b5,0x0,0x1f3d309020d73227]
private def wG1_16:List ℕ:=[0xfd2a6dcfa690d94b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f16866b027f3378]
private def wZDp:List ℕ:=[0xd3580f7b6d3945c2,0xee735d5c146047d7,0x4ae6a61e5e2c1ac3,0xf2a711c8d6c9eaea,0x53d5dc4dbd4c9f7c,0xb0489f4cbfb8fa02,0x678ec7aea0bbda3a,0x8b723da38f5e8a3b,0x82c5ea9ade380e56,0x35eb2cb9618c6ca5,0xebb8419f00efa4bf,0x9134803276068f92,0x7205db6a6d4e5a69,0x315aba93a8368cdf,0x643c66c0a674eb43,0x123fdbc4de9bec47,0x9c0e8e197aa91ffe,0xfd9f0000dc871059,0xe08d46560f296b8f,0xfd1f58da47d1581a,0xe652190906e37430,0xf124aac5928bac99,0x52d49edf9cbd8457,0x3d82c79f94e01a66,0x4db5f894d4e1a918,0xc1fd4719e9b538ec,0x60885200320dc761,0x29fb8dd81a122c11,0x74e56c8be4195e1c,0x11b9df89c34244c8,0x95d1e99304ced380]
private def wEq1in:List ℕ:=[0x81b01e37e9fbe1d4,0x7db815a6720c8659,0x52a21d039510063c,0xcbe443323ea39e13,0xf4f2105db498ea4a,0x66864df97e726a28,0x84264cbd7d57104b,0x60d12203fcfffe17,0xc2eb812d15c555c0,0x10d6f18ef11a1e35,0x6779497af090f77b,0x196eb799d5ef1cce,0xfbb00eb775191950,0x559b794935f4ee0,0x20830484bea45fd6,0x950defd372d62920,0xb6b3610f45e4cafa,0x10f84fffc7033dc6,0x50a56150b9cb2c16,0xb2acb7b0b12a0418,0x4ddd11e48a14b81d,0xa1c97120587f878f,0x98b15700ee6d9589,0x9a341ffd109e6863,0xe483d1b90045531d,0x2c2105b21d0ec03c,0x56717c2698e76e6d,0xf7f44eab89a777d0,0xaa30dfca8cc4262c,0x504d0f8dad53815f,0xa77398c37f3834b2,0x0,0x6fefde399fca0850,0x794f38dbee47a99a,0xb80088040a5a2032,0xbff111b69d7fff99,0xed527ca05f89e84,0x457760e03c99e205,0xcad9f9b5e20d5240,0x2dcdc08d652ba0eb,0xbf75ba940944dc4c,0xd9691d186d6c9db,0x472668bedceacf7c,0xb2c2af4490794f35,0xfbebba7ddd9746e8,0xff22f903545dc4b7,0xe7d3a9b68edf9c5c,0x313990d76af3526d,0xc65236587260a807,0xadb4d2a02e6fe3f9,0xb8e9485773216daf,0x8bc7374148bd173c,0xc49623f5db791e2a,0xeaea9d8533299c8e,0x3f9fcfba9feabdc8,0x7e43de484019340a,0x2d290d3c56a04303,0x4840f8bd51c23968,0x985f60282565536f,0x92116934b565e816,0xce51646c43da8275,0x8c19556d08e4aa89,0xc967a8a88e77b051]
private def wGT_2:List ℕ:=[0x7d675e2f41f6a248,0x0,0x1b6e3439efa17f90,0x0,0xf50a1c4cf374563c,0x0,0xe76e158111499db]
private def wGT_4:List ℕ:=[0xd06b88d2e8187b5c,0x0,0x0,0x0,0x49e39f1d63e530db,0x0,0x0,0x0,0x53ae13bc0d65b261,0x0,0x0,0x0,0x61cc7cb5d5bfc85]
private def wGT_8:List ℕ:=[0x3f41dbf1d3827a7d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa2d94860d9074d35,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xab20bf0d5e75a46a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x108d0d32249036a6]
private def wMk8_0:List ℕ:=[0x89457ffa224411ee,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe9c680064b21b93c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdd90015fe8cd3b4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe676ab09a64addd3]
private def wMk8_1:List ℕ:=[0x50e426b61718fcf3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6446aa11d571eb3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc8ffdef85aceca28,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5e1b279ef8b7aa2d]
private def wCn0_8:List ℕ:=[0x511e5c42d7b3d9ad,0x1af242bfda01794c,0xc547fa735ea9db2f,0x558ec2f81001312c,0xf8a1001d02a7cd4,0x196db201d61e6f6e,0x136b065dfef54417,0xaffd7cb0913e23ea,0x8a596a2a2ab28165,0x3fa277536de2615c,0xb7df2cbe7322b69,0x6966fafdc2b370ed,0xf02b1f3fdc01b13d,0xb197c53a7106e82b,0x7fdea96695f8f49d,0x75e0bf391f7c9f74,0x48f57d54dcd4c097,0x92bd797c8bf23937,0x964efd32ef0a0ba1,0x23fb0e9eb60df413,0xeef5d473f216b4df,0x2f747f4fc5e4042e,0xc650c7c982e5fb69,0x61ca61dd325c80f2,0x538247f2e60b1841,0xff127e294b49a25,0x12a9c3f664ba3e18,0x26446ab44e563124,0xa586d6b291506af3,0x12ac742ae046807d,0xba1741ba5b6aff1c,0x6af329ec7174b18,0xb67bd50a0b7b79f9,0x70af3c13013392b4,0x4cae27981e164bd3,0xaa15ba9f01a21219,0x46810437145fb779,0xda81884e2a1bcd30,0xc0599f1b734a0db5,0xd8c2c9f412e9ff7f]
private def wCn1_8:List ℕ:=[0x3d9cd9918787e6fc,0xcf8bbfedb0bc687e,0x838040fea92e5610,0xa5610f84057a895a,0x55648a163f173310,0xbaed58c5bbbcca3f,0x73c49e3ab47e0f3e,0xa73e37ddb872f156,0x90c6756bae1057b1,0x9b27234b9b38e0d3,0x3dae6f8549e77cbc,0x64c1d1dcb20a3a9b,0x59659babaab15756,0x70b0e2cc587c9410,0x3ecc34f465f3343,0x70d2efba033ba603,0x939ac85fb888d1f1,0xa95f95b346702701,0xc9dc881f4c656f27,0x73a48426bb470ab4,0x1864074cd0bcb65e,0xe97c436a66f75229,0x5a948a250ce63ff8,0xfcca377497bddb9,0x595bc5e19961ead8,0xf754de99becbfe78,0x9fc6b76038fbe64d,0xabf9b0f257549f1f,0x302aa9541b569efb,0xe98e5314c648c58c,0x8dd763102d29cb9b,0x1411159d310bb298,0xdcf691416255b5bb,0x462ece67daa09a5,0x73f74ba6b500e635,0x50d9211dcb79f30e,0x571ed952222923f3,0x382900f97bfd25e1,0x467a22e58aa278b4,0x7832749b5ca9a014]
private def wHn_8:List ℕ:=[0x84ae6298a4997b5b,0x1729876876895d12,0xb77e57760b0e1182,0xab0266fec169eb29,0x7a784da9b5c4b071,0x14463fa713fa6a76,0xce42f1cd5f7265f4,0x497f852e963d9b34,0x9a9fb6e36436faeb,0x72b8176c3100ce8e,0x214b738740b2c2c8,0xe4c2b198880d4fdc,0x35ca04db52ef977e,0xb598083663b698e4,0x3bdb073ed2fe4098,0x5d2dccda737fa420]
private def wCn0_16:List ℕ:=[0xfa0e5918fd30f426,0x0,0x4cef076ca52ba057,0x0,0x60fef58150e8c363,0x0,0xabadc71a756a058b,0x0,0x5601c2e80e50510b,0x0,0x4cceda39a339144f,0x0,0x4e228fa611cdad7e,0x0,0xea01053ec473e31e,0x0,0xc2e9e8de9aad7ee7,0x0,0x6450f869d2c7ba27,0x0,0x52a3c568032e62f6,0x0,0x8ade98de14ab5421,0x0,0x56506ab659067517,0x0,0xa21cdad425eb75b3,0x0,0x8111395affca9c96,0x0,0xc7f90956f15264d0,0x0,0xe79757ba906aebbe,0x0,0x9b2fe56ec49bc53f,0x0,0x8e88b75f002e3337,0x0,0x296401e6520add19,0x0,0x4e1f07b82fa19663,0x0,0x3b1792a1c016b353,0x0,0x31d9ff16248562db,0x0,0xd91867fd9c1c3974,0x0,0xff65c028b0801776,0x0,0x4610420b2c84187d,0x0,0xf7aef987524079c,0x0,0x7d89a0a5dfabb2a0,0x0,0xecacd0db7e9ee233,0x0,0x4f6abb6586b07ffd,0x0,0xa0e90e82e548b0a6,0x0,0x51cfaa12672fdd5c,0x0,0xb698d4f57fea53b7,0x0,0xc707ae0231745e7c,0x0,0xb622aa087d848cde,0x0,0xaaad5ea9b0aedd1c,0x0,0xb0cad14e44a5639d,0x0,0x69eec1589690b25d,0x0,0x6504bd99dc5658e7,0x0,0x6cc3242a238913a4]
private def wCn0_32:List ℕ:=[0x54fd021df8cb1995,0x0,0x0,0x0,0xf3661f4245c6ca7e,0x0,0x0,0x0,0xcd07545b56a8d405,0x0,0x0,0x0,0xbfa0bf2871d65db3,0x0,0x0,0x0,0xaa88111c616a1a9e,0x0,0x0,0x0,0xf372725a6cbc6195,0x0,0x0,0x0,0xb61d3c3b8350b893,0x0,0x0,0x0,0x4abc151e55ae7109,0x0,0x0,0x0,0x312f5e8d0f933848,0x0,0x0,0x0,0x8cb5fb124485ded5,0x0,0x0,0x0,0xab6fa82465ae8fcf,0x0,0x0,0x0,0xc7bb285fccd76847,0x0,0x0,0x0,0xbb9cab15cfbbb7d2,0x0,0x0,0x0,0xa87d483278ba2fef,0x0,0x0,0x0,0x954e4b5f308aece2,0x0,0x0,0x0,0x24c110df12cafb9d,0x0,0x0,0x0,0x5cc1ce82fe84f4b9,0x0,0x0,0x0,0x8da72a454dbbde13,0x0,0x0,0x0,0xc71ac292b3c3a948,0x0,0x0,0x0,0x7bdeddf4514d1c9d,0x0,0x0,0x0,0xb349580640d5a5de,0x0,0x0,0x0,0x21b71bd59e6fbd1e,0x0,0x0,0x0,0x730c2dcd14034b99,0x0,0x0,0x0,0x2c8b1c91d881153a,0x0,0x0,0x0,0x45069dac71157f95,0x0,0x0,0x0,0xb58c5b11b12c13fd,0x0,0x0,0x0,0x1217c5bb1b149c90,0x0,0x0,0x0,0x91388298e902e9b0,0x0,0x0,0x0,0xe22ea233f0368f3,0x0,0x0,0x0,0xf7129faaa4e388e1,0x0,0x0,0x0,0xf8160a9b421a8422,0x0,0x0,0x0,0xbf097354fbfd0a27,0x0,0x0,0x0,0xa38f89837bb243e4,0x0,0x0,0x0,0x74c614d1ba48157d,0x0,0x0,0x0,0xa38d2c7aeafc57ce,0x0,0x0,0x0,0xefaaef3efd4babd1,0x0,0x0,0x0,0xa71732ba7f1ff617,0x0,0x0,0x0,0x9bc85a1b351ebc8a,0x0,0x0,0x0,0x8cfb10a2a12d89d5,0x0,0x0,0x0,0xdf7230366cb52ea7]
private def wCn1_16:List ℕ:=[0x30789c6239c98e4b,0x0,0x320183e1a4400e7e,0x0,0x8430c455a1130146,0x0,0xadbbc95f4740d0ae,0x0,0xafffdca3c3a91bc7,0x0,0xf4ee5e3afd8374a4,0x0,0x826064e2dc4974e3,0x0,0xe887651823c17d25,0x0,0x9f5370ddd7bf9fec,0x0,0x9cf268873876e7e8,0x0,0x602cff08ce5184fb,0x0,0x98b370586e582d2e,0x0,0xe99e98accca4bbb8,0x0,0xd646a2575d7b766b,0x0,0x10640a227573a702,0x0,0xc7026e2e5f15b1b2,0x0,0x9e319deb27c0f95c,0x0,0xbaceb901deb8b72c,0x0,0x668c7867d2951853,0x0,0x8234bda3c1f428d7,0x0,0x4cc198e044d2a624,0x0,0xece9564a172deac,0x0,0xadfa8ea2c3f938f0,0x0,0x17416233fd278386,0x0,0xec9bb9b125e84d40,0x0,0x4392faf2394ec8da,0x0,0xd940249fe2d2cc0b,0x0,0xbba510cdf6520663,0x0,0x76457bbeeb8efff5,0x0,0x4ac9d75dfb665aa1,0x0,0xc33d6e878c325a1f,0x0,0x1fb11b5e5fa99d2b,0x0,0x787317cb9e0bf51f,0x0,0x14e0982f1b3659cd,0x0,0x826106c6e2a5a8d6,0x0,0xfb42789a391e1c24,0x0,0xaec3185a69dffe72,0x0,0x64853f8a041655da,0x0,0xf19985a8792b58a0,0x0,0xd090332c82b6dcbc]
private def wHn_16:List ℕ:=[0x85a6ea5cc92fccdf,0x0,0xfd32a9cd097dbc4,0x0,0xb683c049abc78682,0x0,0xfab6142c899e0407,0x0,0x84bc91d1f26dbfc1,0x0,0x1bb4e4986445b8d3,0x0,0x6648a56f130d223a,0x0,0xf7cec55080ee6e17,0x0,0xc9bad915e39f4868,0x0,0xc26bb1c04a929b3f,0x0,0x7c1af3b297759187,0x0,0x5df7703ba7488cd1,0x0,0x67a822f940a278e3,0x0,0xa2a898d447802296,0x0,0x20b438e311c7315c,0x0,0xb96e7e39336769b7]
private def wHn_32:List ℕ:=[0x91eca98e4afdfd7f,0x0,0x0,0x0,0x56002a623bef8c60,0x0,0x0,0x0,0xf29f90653015f685,0x0,0x0,0x0,0x41ebf7881aa06b24,0x0,0x0,0x0,0x94b2a4279e493b40,0x0,0x0,0x0,0x9a1a6a658f68cc5,0x0,0x0,0x0,0xdcd8b697a9aede58,0x0,0x0,0x0,0x46c0234f65feaa54,0x0,0x0,0x0,0x22d8f0fe7d9b0eaa,0x0,0x0,0x0,0x60299bb5f6597514,0x0,0x0,0x0,0x816508ba4670f762,0x0,0x0,0x0,0xe8791686875020ad,0x0,0x0,0x0,0xcdc1eec4792b55c5,0x0,0x0,0x0,0xbc7feac6d9c32bfe,0x0,0x0,0x0,0x6d07e6a574c60d27,0x0,0x0,0x0,0xb4dfcf08d45d3494]
private def wHn_48:List ℕ:=[0x5a89fa53005b3701,0x0,0x8dccc07e4038afc1,0x0,0x50b29c7babc4c26b,0x0,0xa710e3dd91d05bd8,0x0,0x8d2aaf2554fdf235,0x0,0x5819d5aed00af834,0x0,0x3f0b317afb9afc96,0x0,0xe0943560556392bb,0x0,0x35635764baeb05e,0x0,0xb4f2b9dc4a04fc45,0x0,0xce1be13da4b9e81,0x0,0x38644170cd78f559,0x0,0x495a8c2d51f6a237,0x0,0xc80e7a0af2002dbc,0x0,0xd3d5ba7bfc1104b0,0x0,0x2da41330598ca43b,0x0,0x7a30f4cfb67903ae,0x0,0x3cce9343d89414d5,0x0,0xb019647655d676b7,0x0,0xba5ec99d20825db,0x0,0x9b092e7ae94d998a,0x0,0xc7f2b2a26c2f2d7c,0x0,0x8cd6134e49acb96d,0x0,0xdebf359c46f135e7,0x0,0x5824560695ada456,0x0,0x7e854fc40179f1f9,0x0,0x5add79265a787db2,0x0,0x1b1773471f367818,0x0,0x7a7ca7eaa483cf5d,0x0,0x3ffc3b361b633b65,0x0,0x47e231c974b9d689,0x0,0x878f1bb309f3834f,0x0,0x82abd54d217a3638,0x0,0x64bce17f4f284526,0x0,0xafca8cc8c282230f,0x0,0x2761e94589c22b1,0x0,0xf3d674a90acce434,0x0,0xd3148a1439a8d29b,0x0,0x178ff273712503e5,0x0,0xc3a3cfb0118d9efb,0x0,0xee9e6ee07f80d50a,0x0,0x7e9300c5f18a6ebe,0x0,0x710397e86d092f6e,0x0,0x165f3d21e06ba07,0x0,0xaa2c3d16063e0e9,0x0,0x5dda579d42eb6f65]
private def wT2m:List ℕ:=[0x58a4a0a8aca692f5,0x0,0x6a596f9d020c33f0,0x0,0x63e7c62d7e4d2883,0x0,0x57a50361fe8fb8b2,0x0,0x1b4b9d4b0416e4c0,0x0,0x653cd1629fc7ee5,0x0,0xf45325d4679eca0d,0x0,0x5124366847f0af16,0x0,0x7392c18e0751208d,0x0,0x78184f8d4cc406e7,0x0,0x70af083f52f7e199,0x0,0x51e890d4208d504b,0x0,0xba1a9e363740706a,0x0,0x7eafd8d1175c515a,0x0,0xed32940a367134de,0x0,0xd647d27644a15bf2,0x0,0x925b161852e64d0d,0x0,0x3a55940ee30f4b27,0x0,0x4012b6bdc5379026,0x0,0xaa1dfb385d74d2d2,0x0,0xf28dedd382449c0b,0x0,0x5a11a86a0b34317a,0x0,0xff0edbffdbd10575,0x0,0x445a8dc17cf0fd37,0x0,0x9655861fb240899,0x0,0x4690a0c29e61e096,0x0,0xfcd345e5259b5a03,0x0,0xe75ec6335a75361b,0x0,0xc321cc6229fc08de,0x0,0xd60c532e9137cd0a,0x0,0xe690aa96758c84ba,0x0,0xbfda5b5bbf736bf3,0x0,0x403da2b188dea6c9,0x0,0xc4cd7bf69dafe950,0x0,0xc8d761bc20d601c6,0x0,0xa52687fe9539fdc5,0x0,0x8cab8cead62fcc97,0x0,0xc5669fcf44fb135a,0x0,0x936f480a25046bea,0x0,0x244d0755e5cec597,0x0,0xc996152b39977888,0x0,0x28abdc1d8f3ba89b,0x0,0x3b92332e22731ff0,0x0,0xe47a61261f5fc69b,0x0,0x5f32b1e782e37cf6,0x0,0x1cefdbf576d36cdc,0x0,0x7fd0d84df3abb4ae,0x0,0xf466671542eaa5ed,0x0,0x67aa58ed914acc9,0x0,0xc6de29adebcc2112,0x0,0x8046d05f62419c3e,0x0,0x25a3b7d5c1780d6d,0x0,0xe4e9397f6d27af10,0x0,0x229a071aeccb1a53,0x0,0xb47be69364915e6f,0x0,0x7cb727766a93db39,0x0,0x879176199c7b6ec2,0x0,0x7198956e7da88924,0x0,0xf47de55712b2e850,0x0,0x6946f51fcf25ddba,0x0,0x2e2871bae616268c,0x0,0xebf83dc427f7d63e,0x0,0x26c42d932b12b46d,0x0,0x718fade7f4b121e1,0x0,0x12dba4fa769b6f50,0x0,0x9a8d8061c5e40f7b,0x0,0x512a1ab72337f2e5,0x0,0x920b6a2d0d7a58b6,0x0,0x199f4868094232ca,0x0,0xe2836270caa494e2]
private def wT3m:List ℕ:=[0x3d7f07bc6e8ec679,0x3c893b6830af1027,0x9d6c968b4397f7ce,0xb18290e62dbb17c8,0xf53e9fa3f0f1c0d4,0x991a48d3e3798a63,0xb84b4bd5137e1b56,0xe5ac24cb1a41307b,0x944c26a7f0a21103,0x8514aefac9e5ed5a,0x77bb5ecb6094eaf5,0x8dfec571d01557c1,0x1877db62989e4edc,0xefc510e41d0d410a,0x7b9a7cbb99dbea4a,0x6c71bb67f611c5e8,0xa964d3c185edc2b2,0x15d5a65e2ebb151b,0x62440857d3aa70a7,0x41ed86a333acf4f3,0x645a1f8c7fe73544,0x9ac6ff6430b40b1a,0x72366099fce58b89,0xea03cac9978077c9,0x6e21b4600e3105f0,0x90db011c66d1e046,0xf025c325dee7fa56,0xc3219f390b103b3b,0x106061e744edfc94,0xabeaa6fe5eb1d02d,0x6bff50e47b954a8f,0x69f42ec761081d24,0x9c95ced4842f2743,0xa1aeaec6be1a91df,0x7abfff9547924d39,0x756a6dacde5d2e9,0x7a02e6d6c7b95eb1,0x338fc3b5798cd81f,0x540044b2a305933f,0x198f8f7ab28cbe16,0xadf4a4f2ec87913d,0x7feb4ea565927ff4,0x6a6f0e77a77b819c,0xc24aba2917b1a76c,0xcc69d84e25f2fa13,0xc6105e07dd2fb0a3,0x4ac81225c54a941d,0x1feb7c56092c4e20,0xeb8c2654e3e9eae3,0x6ec8406eb6a040a6,0x2e9f989e711f4d14,0x432be2efa77455d6,0xc9100286dc46c555,0xf1ba1ab9ad30bb28,0xe4b99e4537775b57,0x8dba79022e201e3e,0x1c7647dda3e7ee0b,0x39b69ef462761d43,0x7151f8c6402ab047,0xfc07df0890d5c71c,0x411058502195bea9,0xba83cdfb9b8484a7,0xb2c57b903975307,0x5de17004663e5d51,0xef9fe3e539e4b26c,0x5c910dff86dd960d,0x4eefd36a8fea3671,0x82ff43b6a801d5fe,0xb5d186081a263f83,0x864d95728152b98d,0xb1aff4d936987f12,0x3b890b6134999342,0xc8d4fea078a8f829,0x60c3a63bf32770f8,0x1e9105408eb89746,0xb6c76944035a945b,0x9f727c2b74c26121,0x853da8bb45949918,0x886b1d36a6e832cc,0x75466a7b9f40d815,0xa8dcde8386e65407,0x11abe5898387bea,0x5f53a5d57e03e4a6,0x88f701576fbbf794,0x45716f5562515946,0x1ff2e468b5370619,0xedfc8621cd5cc752,0x568a51b799a507ab,0x67ef5df41adc8e51,0xd2a7aa0c587d393e,0x99eee28c016af86d,0xb3b89e41937c3d0f,0xbb82951c5018f4dd,0xc40fee1644cc6f4d,0x33f8c3832dcd9c19,0xa103df3b730b901b,0x2635610c590381a3,0xd62a44569a5c646d,0xb01231a71e077076,0x2e9ccf48fb068786,0xfb47a0a5ff14f386,0xf8817254d8ea9e0,0x57348dec17823b0c,0x7da06d5b0b6b6c84,0xcb688f1dd860c245,0x236a97ae42994bae]
private def wEq1c4:List ℕ:=[0x9025719d7ce857e8,0x5c84bc6f51965834,0x6c863cb64a569b7c,0x15baefeb6eea89fe,0x886163bdf5c5e065,0xfb59e9b6f30e97f0,0xcd27c5db0ea698be,0xdc7286e923663a0f,0x4c1d63c5b66e08f3,0xeef1d09227f02fd4,0xc59a40b00f1c73fa,0xc046df961e4ba42b,0x8b6f1dcc2b36fcf3,0xf2326657825731ac,0x51ab122d4950144a,0xde32c046569c5955,0xd7fd4c9f757155a0,0xbb1c331150709249,0xf7c8dcd145ec6aef,0x77d5d522d88b3079,0x67eb76bd8d850c9a,0xadcc9b62c0edd9bc,0x472a0f0c673dd0b7,0x1e2fcef81b9a7e30,0xec3a0801b37d134,0x45f6bd22adaa639a,0x81758a0f95fa99e5,0xf099c662eda23628,0x4e477ed1ebe484f9,0xd94d65f9533bd5b5,0x1f54113c52cf9457,0x1af28194d6706593,0xdc75b3ef3dc4c5bb,0xd46a7798fde6c71f,0x2df259fe90955a75,0xc56a8bafe4bf712d,0xf29644847f490293,0xd812d8002d3f1edb,0xca2c4485fde83e7d,0x1e06ab2e8eae9801,0x39eb6f1d7043cb4a,0xb5619af11f6a7f4d,0x16d07159a5880820,0x465af843973996a5,0xd78cdba379034d42,0xc30435cd33766e38,0xbde6e47b32fd941,0xcf1f1a9e3ef2d81c,0x2f0a5d78086c5d20,0x18a5e18a1e4e1964,0xc6dd066d59c1418f,0xb9e3d34f85f09416,0xe0692942c7c757e6,0x6c256f7d111f4be6,0x60375311e022bb28,0x61b463dc85c4c2ec,0xd858c60902f1692a,0xd6d0731c5379749e,0xf64423d9dcdf51f9,0x2b712efc6fb8ba86,0x669ae4276960ac69,0x8abffc953a41b60b,0x826ea88491cf4666,0x6ab1d153eb59c2a9,0x519fd8227cadca8c,0xdd918cc6df472f8e,0x51c259b7262dcd51,0xeddc1d884b4dda28,0xcdf2ed91677472ac,0xae6433bbdcde5cdc,0xc65b0a9f54677f3c,0x3cd03efbe51bec19,0xe5703e95b81d6cf4,0x4af875bbe6463500,0x38eeea091e23d1be,0x99544157144a9bb5,0x965c72986d6c24ea,0x2a00890d71e4bbe3]
private def wEq2c4:List ℕ:=[0xabee52eb42a8e9f3,0x6f978779feeccfb8,0x99afed061da9c06e,0x6f65bbf7b75dcfcf,0x6378d55536c22551,0x3b38fac559bf9776,0x996fe207b0702a45,0xa1fcb0d848dd607a,0x5233cda433bc70a0,0x2df332ffc82c2a9,0x4819b49e3d70623f,0x6fd8929db978f9c,0xd946549b94935bc8,0x435a041534844f1e,0xa059685c044dd9ec,0xa4667a2547d48c5d,0xb36c8d63e9af1d01,0x67e651a96781b488,0x824c21a6be45fd4e,0x1102078166e15db0,0xb34cf8d75435cd7e,0xcd315f3043820319,0xe90472187207cda5,0x4a1857cbdb1a523d,0x7fe067db971dc638,0x8c276632f11f7400,0x2f89934aed4aa5ba,0xf386e7d6bb7c376b,0x979d8319d1e1cb3c,0xcdc88c51ac3e3b36,0x6198b2e76eb1ea81,0xf012bcaa6a43e92d,0x332505bde37a0888,0xbfcd04505da0ae55,0x6a751d33ce99c439,0xf0e96ffd06911269,0x9783c03f3d135a58,0xd29f4a2f4703fbfe,0xaf4f72fc47687a4,0x1c543c117cb7251d,0xd1575e2d9fbf5205,0x5d313e902e60e19d,0x161e23a5edca0a32,0xb7f5ecf24689b64d,0x898e4f70929d1a93,0xed08936a74a2a70,0x92f518489551c890,0x99e0a2e0ddd97f38,0xc587ed414010060b,0xe00f455d44855e6d,0xd191bbc8e8c51a04,0x6ea2ebc364a7e004,0x5d495bb563aa9721,0xb5f54e30af55c8d9,0x34c1ed118c915cde,0x51fb11cf70afd057,0x127a0ed19ca65da,0xba6c13d138264c1e,0xcf99414b1b0c6bd6,0xcc0fc64d6d950490,0x5b698dc58da912fb,0xfd88f255be2107d1,0x428467a8fd606395,0xedbfe7777295f46e,0xead38139423f6a8b,0x3e62791a725ac798,0x26b485ca60cd2a33,0x179014901e2c2fb8,0xee19bf91946c62d3,0x7f54f0c1b14ce1a,0x564c20c0439d70ef,0x387c0974f59a2af1,0xc0617e5c6c8df8de,0x77ea1c00a41ad332,0x7eb631cdf9bd9829,0xc39b74a2a91ccb14,0x11cc13eb1f586c74,0xd7c53cb230e7fe43,0x1a616f725c5c153,0x8e7fc9f311369162,0x828d4e7dc521116,0xac0f6c2dfab570b9,0xa7f2657ac52201dc,0xd6644731fdbb7bf6,0x46257fb5368723f9,0xd92a2f02249d022,0xa9f524333ec7908,0xf5ad8792e9014dc5,0x322018181524fea1,0x34577cb7fba7b96c,0x4ef6c90ccfc83a0e,0x94b243ebeead0213,0x2389ff1138d3c306,0xfea4fa81f230c9ec,0x375819dd0976c03b,0x8c8ab38afc471e1,0x8629ac5fd188545,0x7ed2ffa284b02760,0x7e3bca1f11c30a19,0xe676ab8f545bf6dd,0x1b9a73bc30e44e73,0xae42ade6bb9988d3,0xc2d20671b58c9389,0xd0bdbc6522decb90,0x291764ad756791ea,0xdf25fbfe78abf150,0xc221d6aa65f522f5,0xcb868d17a982dd0b,0x9affbf094b1e270e,0xc7a5fee639b3b316,0x1ff8dd5cef00e420,0x1357b9458a003dba,0xedad71a80aff27b4,0x5b51fafc60a01e45,0x2ff210639409654a,0x10274ee686e90a72,0x18af521fa1cada2b,0x4da32a365cfd0506,0xa938f581b2db8811,0xdb02b07ef4f10c1e,0xd56441e50306ae72,0x35a741504cf6e547,0xa2f296fa82a50fed,0xa6491df3c89a902d,0x5c7d7e1440ad2fb,0x6f96124c7908eb40,0x4a750caa2f22b79d,0x29e4c34ee4562efc,0xf4818d9f3626087,0x79399fdd863b675f,0x6a5570b2bdf51bf1,0x502887f770585e5c,0x4c9ab5b633606859,0xa90af2d6b6d68b43,0x50705cad36e3dc3c,0x1a1c5fa9bd38dcc8,0x586c015c0411e71f,0x2535bcd25f8d0866,0x2e0b20998a0560d9,0xbf44aadcfc76281,0x684da2d5a1a102d8,0x1a3d1000894fa039,0x7d2f589aa984cf06,0x4bfee19f2a54831b,0x5d3ed0277a5d9581,0xa01d302c02a2049c,0xce858b58081ccc3d,0x584783d8e671ddf4,0x75521b1bf788fb83,0x9c482f2266b8931c,0x6819c85df7a741d1,0xd25bc2a8f701a7ea,0x88f09fbfe40e92fb,0xb043595758ab07e0,0x5264ceda06a56176,0xfc7fb220cc51618d,0xd6798d9f517ecca6,0xc7378d5b5ed9840,0xb7a26b9cad54fdec,0xb4632344caa62634,0xbe82ea831f35e748,0x2ba4f645703ccc19,0xf98e28a79d286d53,0x139f2c4e046acc8e,0x8c0f826807bc7371,0x15e909af4a48dd23,0xf4fbfa87a7dec83d,0x3fa8294f998ed6cf,0x7077be121558964c,0x15ab80d65cc85f8d,0x713d85b7085840d9,0x9d287e9203c5607a,0x371963e8d269ea34,0x996189c82147d8d0,0xbdf7a9368565202b,0x1a40a6c0e1b7e9b7,0xe0cee73785c981e5,0xe66bda9d211dceaf,0xdae480b21eaec0b5,0x38cd86c01741e814,0xfb19bc6630194f5f,0x67972aaf16e645ae,0x7c73c5fbc928b06f,0x2e39f02508f87215,0xf2b4938de1f138c6,0xdbdd28619490e0e7,0xba1ed73eda3c7f59,0x81ca313687be360d,0xe21169317600ce8e,0xa36dabe12d3d67b1,0x6c2250078a8d1684,0x60b78cb37a5c689f,0xb031cb071ebc019c,0xa4e0817f445359fc,0x66d7f94589746d5d,0xc62f2efb9119d76d,0x33bfa90a78fc22c0,0x9bf3e21f789a1e6,0xcb16243e0fda9c43,0xaae738dc2e7e5f35,0x995d99c3752f709e,0x659368c3f119e5ea]
private def wU4c4:List ℕ:=[0x31d638a55bef3b2f,0xbed8c843780bf9b0,0xe4564921ca9242f6,0x3e6aeae5d26bc291,0x343524686523cc31,0xdc35745d5a070002,0x3c983fc4d22bb2b,0x919bf01a860e4af6,0x753f2af35e52516d,0x581a3be67afd32bb,0x7752315443c2b60c,0x48840fd8f66a200d,0xcfc51710e80ed879,0x2c125cafc65744ab,0x7c53f64918fe9c58,0xf0daa57685d29521,0xdd0392d6465d4f91,0x3af7a887e45f1a76,0xbc4af26530f2614b,0x72b79be54343e3b8,0xbfb2fa465f65f5a8,0xf35770d6687d27d6,0x68b54104fa1b1f4d,0xc7a67fe1914ba5af,0x8c83d2be8aa3a744,0xde38940a37ee805b,0x3349d4066afb2c2d,0x66a4b1cd460cf547,0x584932ac5f568ca4,0xbc3c3e3f401f899d,0xdd3af59bd6015ad9,0x72f585c5788743a1,0xf0f636390953130,0x6154f671a3569d37,0x433dfe5ff3a752f2,0x52b944e2a0a1b88c,0xb0d2ecc2df88e40c,0x38d6ae9fa8060185,0xa26e09525e31dae1,0x26ac43c932e2c197,0xb4ffa771852461ee,0x78d392e9d2d53f94,0xf527606c7dbc8af1,0xd71d8ce93eeb4e2,0x9db85963404e741a,0x2df5139925a83e1,0xbc9a64eee9863bdb,0x684e6b22325067ce,0x39cc7e9544d510ee,0x14963a11890e1277,0x3ab52ce74beeded6,0xfb8fa9d6dfdbb2bd,0x976afbc392df9228,0x33fb1d5106fafd69,0xe82fd2d76152c76b,0xc144ae3312a56f05,0x1d7af20a180e2e8c,0x8a71a72eb29cf2f6,0xfffe6db3478bdc75,0x1b6d68fd8a71765f,0xdc6eaeac3785bd5f,0x4737ca1091416795,0xff3d3ce00a969c49,0xd4c499be8136d11d,0x87bb650a8921ed0e,0xe6d7491c0726ed6c,0xd49e082705f3017a,0x5feb8c6dd927849,0xac3a396e4e8b533c,0x4f98a419a5cde264,0xd5c5b1cd5b116fb9,0x697da6e245cdca80,0xbf88444994fb1d18,0x7930becce037a15d,0x3b27b296a655eb20,0xc3ff783759541b41,0xf6e7051726d1ea5a,0xc748cf4843592f35,0x534ae3db033f943,0x197e2e2e7f751774,0x60d2e30b7976cdcb,0x94a1b066051c916,0xb0dfee55813785fa,0x7cf4fd92039114,0x72c9ddfbcb437572,0x51d1be4f5b418cd5,0xb2d676a2f536577e,0x6a966894f64c2911,0xf5ed3a759d5e8c57,0x7378c5e7889fad7f,0xb1e1b50c8919a792,0x4193f639f4a482b0,0x5c8c946e4d793d05,0xa0c4b88eb72da102,0x5a861b82a4fa12ef,0x1b8e2d2f44980a5,0x10d54131be52574f,0x52d4e0d76b5436ca,0x89c9056dcca87a04,0x296850d8e4303126,0x6b596821b210d869,0xfda1dfaf5989e92b,0x69c75ddf27c23597,0x1eba0fd9f38f3832,0x2f399fa6b08329c1,0xe9d18bb8da6f2852,0xd81853a29c37f483,0x785ae702dd39e33a,0x48e857f773345bee,0x6552945bf725918e,0x26e2343c716e33cc,0x56c7aeb895e15cea,0xeade2b702a3ab620,0x32b75d90da13ea92,0xe0bc0c265c8606a9,0xd2ddb9989858504,0xd6625a616fc3f4f9,0x87e4bab11e8896f9,0xc9a8202b419f1ba,0x5996521e256028f,0x4e82e952d2d1f685,0x3576833ace9f9b00,0x6a2e610f46d71c72,0x75df0c985bb35c7d,0x91cedee31eb57ab6,0xe3bd576444809885,0xe5f7c0d12ba58d2a,0x1b7379bd9da4f360,0xf7e5777bcb428d1f,0xe2dadaf4c09759a3,0x8a5e7cec46323c8,0xfb216c37532984f4,0x6ab1af165ab00481,0x54dd5fe7bdaf1f89,0x19c6ee9e3f7b210d,0x8afcadf12745b26e,0xaa422236effafa5e,0x408b16528b990561,0x75c96ab441be13e8,0x9222a884b032fe26,0x99f4e7db7112d28f,0xdd937e5c67bddff2,0x49dd9f96cb8b030a,0xb173aacc35d94df8,0x6ee7df47da0669f1,0x90b93f90ee54a44,0xd4f6114910562bfe,0x88a75d440b8d3c21,0xdf4941a5ac94eccd,0xee4f1530e9bfd6ff,0x280d72d024ce3764,0x9b1bc66e0be21c86,0x9a108c5e13628e37,0x672a1f0cf0053d8b,0xb709fe17c5ddd480,0x56f736e55631b686,0xbd145d21ed5a369,0xca84b9adc948ce13,0x64f78ac5f57ccad,0x7c903e97d72d80a7,0xc9454f30ddc71ed,0x5a8b75e485765da0,0x4875172da5e02951,0xf0d7ba437ab78868,0x59fa6bced87613a8,0xb5b232295b3a092e,0xcd513aa49171d342,0xaac9f5ac5fe75f3,0xfc219b2147d2d0e4,0xaa7e9493f93786,0x2b532777c3626002,0xc049983f7c2b315e,0x737908ca21f6ed9a,0x4f53102cf95045fd,0xbc3ebd8d55f6468f,0x4f31ea2ed21d0815,0x8180decdfc7579da,0x15b622345fd0eaa1,0xc8914ddcf1c909e5,0xa20e7ea8a7054653,0x1322bcc87dd86c3d,0x44833d714fc057c2,0xda177ca32f8f8a43,0x53c60c2527f2a844,0x27c1adcd5a8fd01b,0x9ae6488c0511a4d6,0xe14155125ebfe0a2,0x13d48f3f8059e415,0x1d5a37002f914392,0x399f9e52cbdd6e9,0x682516fc9e29e59d,0x73cbf52234c27efa,0x44a92af5d2f3ea0c,0x19333cb3b3d3f82c,0xa5c2f47e87cbff36,0x4808c26d65d68dc4,0xd145267ffed5f582,0x30c4a4929375c15a,0x6c5d2371eb9fd499,0xd04ddf351fb5ad9e,0x8bc15d33226d9fd9]
private def wV4c4:List ℕ:=[0x76a7ee1aa6f631c2,0xf856a8bc1e9e279,0xad9b0b664f071c5e,0x184481adc61dd459,0x333ea28e011b6068,0x1a6aa8f527c5ed5b,0xbf0f7f0bd90a0b15,0xa1e8e82e4404f556,0x82c7f840838c921,0x57561783f5982182,0xb4eddf9ca0fb4a0e,0x4a010c8485ca342,0x96712efae7bebd37,0x570f92ad9bfea220,0x6ba054fb01347c58,0x2094558e5a509891,0xb264f9b9589ccd47,0x896dbc6b2505d2ac,0x8eef04d8b086585b,0xe1d65493a64419ea,0xc80c1483f1711bff,0xc1431bdcd6bc3fb9,0x961bffa8ccf4964e,0xc9c6e21af50213c4,0xfb9f415187d493e5,0x5aaf60088e47343f,0x6be90b8acaa5b3e4,0x76a291faf67ebb21,0x592b29495cf01420,0xc3c2114a865bd27c,0x3474441250f4a4a8,0x9545c191cccb183c,0x7c665961a8137923,0xc1c7f31b2545d970,0x4870329a71bad4e8,0xb0131e05377c72ad,0xb47e6c222ad543ae,0x85c1b3c6492b2934,0xace47f1ec881fb4f,0xb508316b58280ab5,0x19470ac3150f3c84,0xae2814a9008cdff1,0xe7492d00391e3784,0x1cdc4fca7b1b6895,0xe296eb874f2f44bc,0xf17591f39c62497f,0x77ce08bd55cafcf6,0x65a0a26b0da2b9d,0x1f24f5271328e439,0xf041eb1b5301d73e,0x6fe467c69dbd4ad0,0x9e92694337b7011e,0xb3652cc5e9667f06,0xa134ba2d91659896,0x29b26fd00ec290ef,0xee97b9bd8b9c85a,0x4092bcd474ff4e7a,0x4378871cc177278c,0xbd8cf33722064f49,0x99a6b46d21829054,0xf0a110fd6fc2a682,0xa8932e673166a01,0x6bcc5ae6869466bc,0xa0a725beedbbde19,0x38b117e6c7673a93,0xbcc86ab099a400a6,0x4a767666dcc49edc,0x5505e036abaf42,0x9b00622e6a6052db,0xc6acda3e120f7728,0x4f7732ccde406f49,0x1cf5ba0a89b1f1a,0xed30bc29dc1caedd,0xd0174f25c4898bfd,0x150fa90d3f8d2aa1,0xea2ddb3701619574,0x9cdf449257860d84]
private theorem chk_c1_GTT5 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xf6930360043a3c2b] y*wordsEval η wGT y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wGTT5 y:=
 kron3_eval η y [0xf6930360043a3c2b] wGT [] [] [] [] wGTT5 [0x1fc700beba2e42f4,0xec3275975e8fee2,0x6f2981f70512403b,0xe4f853045e5279f] (by decide) (by decide +kernel)
private theorem chk_c1_G1sq {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1 y*wordsEval η wG1 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wG1sq y:=
 kron3_eval η y wG1 wG1 [] [] [] [] wG1sq [0x104500411100440,0x0,0x0,0x0,0x105100155554141] (by decide) (by decide +kernel)
private theorem chk_c1_K2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xc81bcd8547a4f32a] y*wordsEval η wGT y+wordsEval η [0x2cba54116a9514fd,0x0,0x641eb5a1dc4f12d3] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK2c1 y:=
 kron3_eval η y [0xc81bcd8547a4f32a] wGT [0x2cba54116a9514fd,0x0,0x641eb5a1dc4f12d3] [1] [] [] wK2c1 [0x185600ca8d379078,0xd462dd90404dedd,0x75301589184d1323,0xdeb19b919e75972] (by decide) (by decide +kernel)
private theorem chk_c1_R1 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xb1552ba41870080b] y*wordsEval η wGT y+wordsEval η [0x39abc1a2836afa56,0x0,0x360473286eee54c5] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wc1R1 y:=
 kron3_eval η y [0xb1552ba41870080b] wGT [0x39abc1a2836afa56,0x0,0x360473286eee54c5] [1] [] [] wc1R1 [0x17f34043a12203cb,0xa02400e889f1fe3,0x43da15b99b5fee96,0xaea26d3f05d85b5] (by decide) (by decide +kernel)
private theorem chk_c1_P1 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xf64e70d2fa40a1d7] y*wordsEval η wGTT5 y+wordsEval η [0xf164944321c5b6fe] y*wordsEval η wc1R1 y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wP1c1 y:=
 kron3_eval η y [0xf64e70d2fa40a1d7] wGTT5 [0xf164944321c5b6fe] wc1R1 [] [] wP1c1 [0x66317bad304f9eae,0x7973ba1e2b9bfd2c,0x3e5ad9e4f741504c,0x36a32d4c91d216ca] (by decide) (by decide +kernel)
private theorem chk_c1_V4G {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x31b8da79fa5e562] y*wordsEval η wGTT5 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wV4_4_GTT5 y:=
 kron3_eval η y [0x31b8da79fa5e562] wGTT5 [] [] [] [] wV4_4_GTT5 [0x1f2d85d18fccf89,0x8fa7fc3990d517,0x1a6c01978e99679,0x171f2e91bc79e58] (by decide) (by decide +kernel)
private theorem chk_c1_V3G {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x8992a2c604fdc340] y*wordsEval η wGTT5 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wV3_4_GTT5 y:=
 kron3_eval η y [0x8992a2c604fdc340] wGTT5 [] [] [] [] wV3_4_GTT5 [0x506eaa1a83182007,0x3f173478ba621e99,0x48fbd68c023837bd,0x6d7378e620396426] (by decide) (by decide +kernel)
private theorem chk_c1_V4K {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x31b8da79fa5e562] y*wordsEval η wK2c1 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wV4_4_K2 y:=
 kron3_eval η y [0x31b8da79fa5e562] wK2c1 [] [] [] [] wV4_4_K2 [0x1db7fcddf2d72d3,0xc1fcff6d7e7233,0x71f5721ca40960,0x80f6a09c4ed45c] (by decide) (by decide +kernel)
private theorem chk_c1_P2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wV4_4_GTT5 y*wordsEval η wG1sq y+wordsEval η wV3_4_GTT5 y*wordsEval η wGTT5 y +
 wordsEval η wV4_4_K2 y*wordsEval η wK2c1 y=wordsEval η wP2c1 y:=
 kron3_eval η y wV4_4_GTT5 wG1sq wV3_4_GTT5 wGTT5 wV4_4_K2 wK2c1 wP2c1 [0x5d1179ff60ef8b11,0x75bc9941c4e30564,0x73f06cd48538f9ef,0x440f074d4a18de8e,0x19159f040ef09e60,0x7230f047c1ba6ed7,0x32e7d85eeb0c7dea,0x84d274e25b94ee] (by decide) (by decide +kernel)
private theorem chk_c1_bez {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wU1c1 y*wordsEval η wP1c1 y+wordsEval η wV1c1 y*wordsEval η wP2c1 y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η [1] y:=
 kron3_eval η y wU1c1 wP1c1 wV1c1 wP2c1 [] [] [1] [0x5262accbdc09adef,0x332fe361996929ea,0x2e6bb934f4d6d87e,0x72c9df8d7755cf64,0x312c6119b141c661,0x745630a0b8005f4d,0x26c10880e04c1c92,0x7be7a127e4d99bfc,0x180a71a3742c78be,0xc58867fd4b6151] (by decide) (by decide +kernel)
private theorem chk_c4_s16_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wGTT5 y*wordsEval η wGTT5 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws16_4 y:=
 kron3_eval η y wGTT5 wGTT5 [] [] [] [] ws16_4 [0x4445405415514417,0x0,0x1541054000114104,0x0,0x4141510104505106,0x0,0x5114544400410157] (by decide) (by decide +kernel)
private theorem chk_c4_s16_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η ws16_4 y*wordsEval η ws16_4 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws16_8 y:=
 kron3_eval η y ws16_4 ws16_4 [] [] [] [] ws16_8 [0x5445441151051156,0x0,0x0,0x0,0x5010414514104116,0x0,0x0,0x0,0x4041505115440052,0x0,0x0,0x0,0x555415411445541] (by decide) (by decide +kernel)
private theorem chk_c4_s8_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1sq y*wordsEval η wGTT5 y+wordsEval η wK2c1 y*wordsEval η wK2c1 y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws8_4 y:=
 kron3_eval η y wG1sq wGTT5 wK2c1 wK2c1 [] [] ws8_4 [0x4b247c9be10af35e,0x4c2b771b3b3a088,0x1ccf700137258157,0xa89fcd4cc5dc63a,0x2c7efa956e3f6d1,0x2c891b64915bbd3,0x12f59512af998863,0x461979b2dc6285a] (by decide) (by decide +kernel)
private theorem chk_c4_s8_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η ws8_4 y*wordsEval η ws8_4 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws8_8 y:=
 kron3_eval η y ws8_4 ws8_4 [] [] [] [] ws8_8 [0x1414515110111015,0x0,0x405555545505100,0x0,0x5554001050455412,0x0,0x1415455455451445,0x0,0x5104510551050406,0x0,0x5110540114414542,0x0,0x5400540455150506,0x0,0x514551140441151] (by decide) (by decide +kernel)
private theorem chk_c4_K3 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x3693c979cb4f5e71] y*wordsEval η wGT y+wordsEval η [0x85003ff4678956c7,0x0,0xa6c24e91b9e37ee5] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK3 y:=
 kron3_eval η y [0x3693c979cb4f5e71] wGT [0x85003ff4678956c7,0x0,0xa6c24e91b9e37ee5] [1] [] [] wK3 [0x68adbda661d7c41,0x3129524f80ad627,0x1fe140be98eb4d2c,0x33f08d71d53e0f4] (by decide) (by decide +kernel)
private theorem chk_c4_K3_2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wK3 y*wordsEval η wK3 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK3_2 y:=
 kron3_eval η y wK3 wK3 [] [] [] [] wK3_2 [0x1515401154414415,0x0,0x5545410114500,0x0,0x4104010100105153,0x0,0x5041540011445053] (by decide) (by decide +kernel)
private theorem chk_c4_K3_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wK3_2 y*wordsEval η wK3_2 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK3_4 y:=
 kron3_eval η y wK3_2 wK3_2 [] [] [] [] wK3_4 [0x5104410140004446,0x0,0x0,0x0,0x1010150100440140,0x0,0x0,0x0,0x5054155011541142,0x0,0x0,0x0,0x1404505000501011] (by decide) (by decide +kernel)
private theorem chk_c4_G1_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1sq y*wordsEval η wG1sq y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wG1_4 y:=
 kron3_eval η y wG1sq wG1sq [] [] [] [] wG1_4 [0x145145405100541,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x54151454011140] (by decide) (by decide +kernel)
private theorem chk_c4_s4_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1_4 y*wordsEval η ws8_4 y+wordsEval η wK3_4 y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws4_8 y:=
 kron3_eval η y wG1_4 ws8_4 wK3_4 [1] [] [] ws4_8 [0x1ac1f803765cc7bb,0x9dee49fe9a0c413,0x38d1244d2e2617cd,0x1a93af8e5b3b7f1d,0x32b629777baac4c6,0x330f7a15d729339e,0x3f8a47edf31d6a46,0xc2c606746054159,0x152241444ad44c0,0xcbb781861b2e8c,0x20fb0fe920d6977,0x15575d7be176b97,0x2e647bd0483fa9e,0x2f2a0d30df0436d,0x2488e2487406e9a,0xb4284f5abec60e] (by decide) (by decide +kernel)
private theorem chk_c4_K2_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xcd4fbc9f1bcf7807] y*wordsEval η wGT y+wordsEval η [0xe45f2b5c589ab8e7,0x0,0x1a96a7b000e669e9] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK2_4 y:=
 kron3_eval η y [0xcd4fbc9f1bcf7807] wGT [0xe45f2b5c589ab8e7,0x0,0x1a96a7b000e669e9] [1] [] [] wK2_4 [0x18f32eb1c87c1d7c,0xd1a36b336441d86,0x7753ec3fce898c7a,0xdb0f141974fe281] (by decide) (by decide +kernel)
private theorem chk_c4_K2_2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wK2_4 y*wordsEval η wK2_4 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK2_2 y:=
 kron3_eval η y wK2_4 wK2_4 [] [] [] [] wK2_2 [0x4504455410544007,0x0,0x1101541045154405,0x0,0x4550011514011047,0x0,0x1055550155444044] (by decide) (by decide +kernel)
private theorem chk_c4_K2_4s {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wK2_2 y*wordsEval η wK2_2 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK2_4sq y:=
 kron3_eval η y wK2_2 wK2_2 [] [] [] [] wK2_4sq [0x5505054454000056,0x0,0x0,0x0,0x5445004100405413,0x0,0x0,0x0,0x5500040101454102,0x0,0x0,0x0,0x4415111011051057] (by decide) (by decide +kernel)
private theorem chk_c4_K2_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wK2_4sq y*wordsEval η wK2_4sq y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wK2_8 y:=
 kron3_eval η y wK2_4sq wK2_4sq [] [] [] [] wK2_8 [0x1005140414005554,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1055450410145145,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1114100015501155,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4551511455555516] (by decide) (by decide +kernel)
private theorem chk_c4_G1_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1_4 y*wordsEval η wG1_4 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wG1_8 y:=
 kron3_eval η y wG1_4 wG1_4 [] [] [] [] wG1_8 [0x1041540541550150,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14015050155045] (by decide) (by decide +kernel)
private theorem chk_c4_s2_16 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1_8 y*wordsEval η ws4_8 y+wordsEval η wK2_8 y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η ws2_16 y:=
 kron3_eval η y wG1_8 ws4_8 wK2_8 [1] [] [] ws2_16 [0x1dcb7b0dd1bb732,0x78beee2de56b7db6,0x41635c343acefec,0x42de234ab91255ef,0xed07af906e8434,0x3b81a9570e30b080,0x71bbd2023d89451a,0x27a6e5ebba1a6ce5,0x68f5724c6c74ea44,0x1f277a4e340895f5,0x19eb9146530c388b,0x36abd9f7b186b5ad,0xfade2e58adba017,0x126dd41d7a52d785,0x63c7633aa5d9d1b6,0xafc8805d196faab,0x37728acdbf444d,0xc418e49830b2431,0xaf2946ea3c6c08,0xa9cdeadd0e1474b,0x1bcd34bf524113,0x6ec3db2660d86b1,0xd3096e8ca81f022,0x5abacbb80936e70,0xeffe8c42415ae28,0x33a7e08796afd45,0x3df38e8a43db3f4,0x734af3c89dfc67f,0x19b4961d1a48707,0x2ed4df74ca0ea4c,0xfdf4af81b10e378,0x11537529159d97b] (by decide) (by decide +kernel)
private theorem chk_c4_D8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xa826caf61d4c7c47] y*wordsEval η ws16_8 y+wordsEval η [0x25ab474ecebe5694] y*wordsEval η ws8_8 y +
 wordsEval η [0x9266172ec17394dc] y*wordsEval η ws4_8 y=wordsEval η wD8 y:=
 kron3_eval η y [0xa826caf61d4c7c47] ws16_8 [0x25ab474ecebe5694] ws8_8 [0x9266172ec17394dc] ws4_8 wD8 [0x3e6d8f63fc4d08c7,0x6ca045aad8098652,0xb651c66305a76bd,0x5dc74f77493a19d6,0x3481cdb5531820f3,0x30d6af970b602fa3,0x7c8647ef561a41dc,0x290b895e5ff1dc31,0xbc78b507ba8b457,0x1a5c00088c4028ba,0x113aa61f59ff5df9,0x3f8b4344eb5a615f,0x3b7e32e0f8332dfb,0x1571346dd695d24d,0x7ec302324bb67938,0x9d0b1ff9a0a0011] (by decide) (by decide +kernel)
private theorem chk_c4_B8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x595174694217ec6d] y*wordsEval η ws16_8 y+wordsEval η [0x3127d29c816015ac] y*wordsEval η ws8_8 y +
 wordsEval η [0x217053dae11f568] y*wordsEval η ws4_8 y=wordsEval η wB8 y:=
 kron3_eval η y [0x595174694217ec6d] ws16_8 [0x3127d29c816015ac] ws8_8 [0x217053dae11f568] ws4_8 wB8 [0xe15aa323d1f0419,0x18ac63a06c56a24,0x8d46a71a2efec53,0x15030011c9226d7,0x129687f3c3c6b48f,0xdcd05a98078a79,0x14deee4f4451cbdd,0xb4826596b060f3,0x398bb9885de24921,0x67fc87e35d5e74,0xbd2cba049a22922,0xe780149c078442,0x1a80d72b417dc5f3,0x5d5a888afca48a,0xbef920b56867649,0x22c8977b100223] (by decide) (by decide +kernel)
private theorem chk_c4_Z8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xd47272db234a2f47] y*wordsEval η ws16_8 y+wordsEval η [0xadbf2eb6617f34c7] y*wordsEval η ws8_8 y +
 wordsEval η [0x23a69074e435db08] y*wordsEval η ws4_8 y=wordsEval η wZ8 y:=
 kron3_eval η y [0xd47272db234a2f47] ws16_8 [0xadbf2eb6617f34c7] ws8_8 [0x23a69074e435db08] ws4_8 wZ8 [0x6b11e6e462953694,0x19778aba1fcbeb08,0x309bd09d34ece330,0x142ebb6ed15b5e0c,0xc29c03eab8e0043,0xd3c37f5be59e3bd,0x6396f5044bbd3c67,0xbc6f5d3cbff0b63,0x5e089998b2ef93ed,0x60d8bc38a0c422d,0x3ddcb17d438df808,0xebb9829033f5ec3,0x2cd8332273ef14eb,0x594f74195646db0,0x21f2e945b86bf395,0x202c0e213b55783] (by decide) (by decide +kernel)
private theorem chk_c4_D8_2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wD8 y*wordsEval η wD8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wD8_2 y:=
 kron3_eval η y wD8 wD8 [] [] [] [] wD8_2 [0x5500415404405403,0x0,0x4415555114510116,0x0,0x1414014445441401,0x0,0x401154151515544,0x0,0x1550010155000,0x0,0x5514415050101556,0x0,0x1441100151004451,0x0,0x5015005040515143,0x0,0x101544515110150,0x0,0x115455404145541,0x0,0x1040154005040015,0x0,0x5114541005540417,0x0,0x14044504450144,0x0,0x550551450441054,0x0,0x10155545551000,0x0,0x4541515041145506] (by decide) (by decide +kernel)
private theorem chk_c4_D8_3 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wD8_2 y*wordsEval η wD8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wD8_3 y:=
 kron3_eval η y wD8_2 wD8 [] [] [] [] wD8_3 [0x31f0175baf81bfb4,0x20fe21f3fa7d9329,0x7f8ed6ace912deb7,0x486ff84d80f55891,0x4f8af8a0ba8cf98b,0x7bf56b0da2936910,0xc41b9261a345b6b,0x7456cd40eb295131,0x28fd6a39b27cddac,0x4d68cbf95d36f51,0x2cde4837f46c1004,0x7fbdc4243c1589d6,0x732f995363ee673f,0x21b8344021a50d3a,0x2d6d0a6df89c8e5e,0x7fb596f1c742afe5,0x3aea7cf0ea2ca04d,0x13bb3720aea99c2f,0x3472ea8e3a076287,0x23b060789ec6b2fb,0x4ed175268addbce0,0x499829e0e739d84e,0x1b52086b78944def,0x66dce93cae34af69,0x263671b3f62c64fb,0x4e93a673fd2aa76c,0x301a275e08a02546,0xfe726c3e3630118,0x3b03eb1216baf0c0,0x3ba2e5b6d55d4942,0x6cfeb7c0de720b44,0x257dcf34e49045fe,0x253273f2736c3c63,0x326356b0974fccb5,0xa8f8bfd0e68bf00,0x38958c5af329e6cc,0x2886698571bc5cee,0x4ce2ef53f33d99b0,0x18c0d9ca71641643,0x15eaedcaa6291a98,0x3bd84ee75d829ee2,0x536630f7ceec0f4d,0x379e2da7fb59019,0x3051795128c04231,0x3fbda640fcd0a52,0x6c81cc0e85e19488] (by decide) (by decide +kernel)
private theorem chk_c4_B8_2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wB8 y*wordsEval η wB8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wB8_2 y:=
 kron3_eval η y wB8 wB8 [] [] [] [] wB8_2 [0x4041555541141557,0x0,0x50140150405555,0x0,0x4445055450140007,0x0,0x5515015040551552,0x0,0x5101104505400043,0x0,0x44105550514104,0x0,0x441150504401005,0x0,0x4410110051150117,0x0,0x401501000101115,0x0,0x1410545044411440,0x0,0x4054114514104417,0x0,0x4144011411451453,0x0,0x5554511111000103,0x0,0x4514010450115547,0x0,0x1410504504500510,0x0,0x5451501550150502] (by decide) (by decide +kernel)
private theorem chk_c4_G1_16 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1_8 y*wordsEval η wG1_8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wG1_16 y:=
 kron3_eval η y wG1_8 wG1_8 [] [] [] [] wG1_16 [0x4404514110401406,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100405100510504] (by decide) (by decide +kernel)
private theorem chk_c4_ZD {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wZ8 y*wordsEval η wD8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wZDp y:=
 kron3_eval η y wZ8 wD8 [] [] [] [] wZDp [0x7a0014a000e93a52,0x2bb542d998086f6f,0xca511e71dbc55c2,0x63922b4034805260,0x73ebccf2a7323a83,0x1edf06ccfed5cef1,0x360193f6b7b20021,0x74e75479c7fe77af,0xc0c8d2c1220ce14,0x6887924e3b786614,0x3f10f3dad5f2b86f,0x34e496487984ab12,0x686c62d31c62039b,0x20065b4b914ef311,0x462b67b42a742ff0,0x75089c81f655f465,0x52070bd255021647,0x79323939f8594731,0x7e1aec4d93e3cf3c,0x1506a61e8afd0d08,0x40998360165349ae,0x27ae94400306a10e,0x8704c5c14adbe71,0x33ed873856838513,0x165496d9580cd181,0x6e0d361080f9edbe,0x2966dc66ef6c69a9,0x70def3c7e4a60903,0x1c16313c32a02c69,0x4405c36160db6729,0x7dfe30337212c909] (by decide) (by decide +kernel)
private theorem chk_c4_Eq1in {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x6383e347d025c1bf] y*wordsEval η wD8_2 y+wordsEval η wB8_2 y*wordsEval η [1] y +
 wordsEval η wZDp y*wordsEval η wG1_16 y=wordsEval η wEq1in y:=
 kron3_eval η y [0x6383e347d025c1bf] wD8_2 wB8_2 [1] wZDp wG1_16 wEq1in [0x50c86cf84732de38,0x5bb3406dd6b06588,0x7fd979d22e94844,0x5031deef02592c33,0x4927bf05f46538c,0x6eda0a2ce8c37fba,0x341d2c3071057026,0x7855c8ec4481d64e,0x7f295f8c46058aa7,0x1326e7a36bc8429e,0x58758cf4e0ff789e,0x71a94790a2de4518,0x59d685254453828,0x10bc22b327feabef,0x37b1e42907a44b99,0xe3dd7c929304ab7,0x69b2a28c5a0d95a3,0x553ccb51a609e5bb,0x5df2acbe64f3f516,0x5542695e468c2db2,0x7e4bf057601b4152,0x51495a192f3bc544,0x3897d6af56b582e7,0x14e817ebeb930caf,0x24d919a5d73d3748,0x4177f2de635ca818,0x2d621d0e91fd9b2c,0x18e608ed649d6e91,0x32778c6931a899c3,0xf46317bfa2e9495,0x50d54f144ffe5c30,0x0,0x9987d9e5d213760,0xb1300cf38a292de,0x708daca90189fa6,0xa6f421ced7fd99f,0x61c278cac364dfc,0xd9fc8534a438c0b,0x475295bfe7423d0,0xf57263c5e6b38a9,0xfbd48f37955ad14,0x27b82e2892ebf89,0xb78da40011ad2ac,0xe675dbe8352711b,0x5e85e13b917a0b0,0x20a512d4db6ba9d,0x459b875c973942c,0x1cdfa6953793adb,0xefe708a70e50ee5,0xac87d56f49c8d87,0xba3255818661355,0xac7f0d0cb64b9a4,0xbe84e85867cc4d6,0xa41deaf07247e82,0x60329e98a38fce0,0x287fd7424e82bc6,0x753a82abf9f0689,0x85b35125f2991f8,0x42804aa40d4a625,0x30ff9b413bb640a,0x5a188fa877861eb,0x1e308accba7d73f,0xe10cc15723a0077] (by decide) (by decide +kernel)
private theorem chk_c4_Eq1 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wD8 y*wordsEval η [0xf71cd499cbeb6ce1] y+wordsEval η wZ8 y*wordsEval η wEq1in y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wEq1c4 y:=
 kron3_eval η y wD8 [0xf71cd499cbeb6ce1] wZ8 wEq1in [] [] wEq1c4 [0x1428d486cbf4ef18,0x1ab429ff8ca76633,0x6bf254606a6caed9,0x68b3fdd6ba0daca3,0x442c1ddb77378340,0x5dd543414f3c798c,0x6a424b2251cbb040,0x589245393b127512,0xe5875b0eb0a579a,0x2f155deb4834aa6d,0x70f3f082b071b515,0x798c970821fb2b07,0x47ab066721dd33f6,0x4bceeafbf13222b3,0x7988cef238188276,0x5186ff3a67733710,0x7902a5c7222c5ba0,0x2b6374d35bdb5f69,0x5b038eb6c0bfde99,0x310693058019595e,0x59c6f22d8bbf445c,0x105f15a88a77645,0xb888c44ce5d2b0a,0x6baf98e0f0929650,0x42ef280820752110,0x11d343d26aefd607,0x23530d0eda298846,0x63d2beed64af2155,0x60161a98af799eda,0x698d4e707d9e340d,0x4370f4e778fc9759,0x4bbd47d21f50b4b4,0x5b620a5b5c8fef,0x14eceba81db8517d,0x3aaedfccac60f862,0x3500512f9ece450d,0x6b60024b33462836,0x51ea69382d929e81,0x279c85c2476a2f81,0x5b4f56e2759e6d89,0x37cc4d5f47b362bd,0x131bdc5f007feff5,0xf48fab0c29825b2,0x76bf7bff5913d08e,0x42c59c44e0167454,0x4c9256f2e34f8cc7,0x442b7033b22ad029,0x1a44d613b3586e4c,0x6cc5851b0d17f00b,0x7582ea9a04f6ff63,0x6c4ada1fcc0a3b7f,0x1a68adcae902621a,0x196ffe81aca5e482,0x38a909b527aade6f,0x79297acfb64392b6,0x22eeed690a91d397,0x63bbfb535f706cd1,0x3efca9f4a9fef675,0x35f7d2ce6760ad36,0x7b5d4f131e0ab153,0x3ca38b612515a39,0x66cd9f92cd919444,0x4b2ed69b425286db,0x5d4da600cc118b99,0x67494fef19cd2a05,0x76669a49543e0717,0x6be5352e44383eb2,0x393d77dc07932de,0x5918e03629b2721f,0x38cef766c45f23f3,0x768650eb83664aaa,0x1b7c6125e6a3d4f5,0x64022648596dc5d6,0x1e7cb12c28bc49df,0x5fea445d7c384654,0xe8119e996e6780b,0x1cb88acd0af5af8a,0x5dd107caca491b92] (by decide) (by decide +kernel)
private theorem chk_c4_GT_2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wGT y*wordsEval η wGT y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wGT_2 y:=
 kron3_eval η y wGT wGT [] [] [] [] wGT_2 [0x405010455451054,0x0,0x104500411100440,0x0,0x4554540145055503,0x0,0x105100155554141] (by decide) (by decide +kernel)
private theorem chk_c4_GT_4 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wGT_2 y*wordsEval η wGT_2 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wGT_4 y:=
 kron3_eval η y wGT_2 wGT_2 [] [] [] [] wGT_4 [0x1551141511540454,0x0,0x0,0x0,0x145145405100541,0x0,0x0,0x0,0x5511004401501057,0x0,0x0,0x0,0x54151454011140] (by decide) (by decide +kernel)
private theorem chk_c4_GT_8 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wGT_4 y*wordsEval η wGT_4 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wGT_8 y:=
 kron3_eval η y wGT_4 wGT_4 [] [] [] [] wGT_8 [0x5100144540405103,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1041540541550150,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1105445401054551,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14015050155045] (by decide) (by decide +kernel)
private theorem chk_c4_Mk8_0 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xc9b53cd964464e9] y*wordsEval η wGT_8 y+wordsEval η [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc615b7b9f8dc18e1] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wMk8_0 y:=
 kron3_eval η y [0xc9b53cd964464e9] wGT_8 [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc615b7b9f8dc18e1] [1] [] [] wMk8_0 [0x11aeaf8409e4e01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7c23cf1b809eb87,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7ae20cb0f58120d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xcfa2e2d3f4eedb] (by decide) (by decide +kernel)
private theorem chk_c4_Mk8_1 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x1d7e8695b4634183] y*wordsEval η wGT_8 y+wordsEval η [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4d82e84db9bc39f] y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wMk8_1 y:=
 kron3_eval η y [0x1d7e8695b4634183] wGT_8 [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4d82e84db9bc39f] [1] [] [] wMk8_1 [0x2c6ff317b1fe6cc,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd22a8a5de2014bc,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xddf4789de79d9ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d9d4db884a5b15] (by decide) (by decide +kernel)
private theorem chk_c4_Cn0 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xc83bf6a1fa960d11] y*wordsEval η wD8 y+wordsEval η wZ8 y*wordsEval η wMk8_0 y +
 wordsEval η [0x249b2e1db9f949b3] y*wordsEval η wB8 y=wordsEval η wCn0_8 y:=
 kron3_eval η y [0xc83bf6a1fa960d11] wD8 wZ8 wMk8_0 [0x249b2e1db9f949b3] wB8 wCn0_8 [0x1765b798464624a5,0x386b07234f25ec96,0x66e6d2f5c662ea91,0x82f8083ed1031ef,0x6406b2b8db1e0e14,0x5ac9db4b4ca97d20,0x4eb0087358e60f2a,0x70c7ec98c00574d0,0x1ee74ca61bba06f3,0x5315c5818f8c67a4,0x7f4de5452dc0e366,0x29bceac956b7740c,0x39b1ce29c372b5df,0x1a8c51310cb067fe,0x1bb82adac39600b6,0x2420bc6a735f559a,0x4c843353638b8b11,0x3afcb213267988a9,0x2dc346b6eec0e853,0x45973ecbf0cf778d,0x5d7e878866bb7a05,0xafdc62a7ca2a72e,0x660d524b9ccb480b,0x442bd2407505aa26,0x74ca0940ed951dc4,0x73ffc50851256e0f,0x65a577753bfcfc6c,0xc3af53ec33ac3fc,0x5f9c5c1ab030fe74,0x10248bb22a5cae5c,0x4d30418206b29028,0x214531dfd10e3781,0x4e37305d700f5c1f,0x3fa0403e7e7e260b,0x28ea16cb9b4fb168,0x41b10f73974fd9c2,0x5cc1580cef49df86,0xb149615989b8080,0x6507201c30bff7fa,0x425b080e4d058bd0] (by decide) (by decide +kernel)
private theorem chk_c4_Cn1 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0x919d5bb25a2f5715] y*wordsEval η wD8 y+wordsEval η wZ8 y*wordsEval η wMk8_1 y +
 wordsEval η [0xf8accd176f8f41eb] y*wordsEval η wB8 y=wordsEval η wCn1_8 y:=
 kron3_eval η y [0x919d5bb25a2f5715] wD8 wZ8 wMk8_1 [0xf8accd176f8f41eb] wB8 wCn1_8 [0x254d9f4cedfcf80f,0x747b245f9cda0e60,0x75b521438be09f58,0x4533b79e69b79889,0x7fa4b2873df6b18f,0x7c66f67806710b8a,0x161932830f1607cd,0x11180de5e58bd5ef,0x1a8530126cf9d454,0xdfb5b6c61afd6b0,0x7851d99278a1cfba,0x2c3a9f60af2e6db1,0x4493cd8bd0fc3340,0x7e9f79b25639ed80,0x2f4a06e6c7d98bff,0x201a513e5b383f85,0x4f21cc4fb12a410f,0x7d9f02f1a01c4648,0x649fe06143a1a73c,0x25b43ba96a1fe719,0x631f0d2e245603b3,0x134c21ea8e29c787,0x6c5ea694f488a701,0x4d5bcb547eee302,0x7dff5ab8c6e401d5,0x1b4fa0d9beb60230,0x7ecec27c8998d23,0x591c2519344020c1,0x717522b0641ea4d2,0x7b3374a52eb73ed,0x4c09788d7706e929,0x41cd0451096b5cc7,0x3b158b498567e3b1,0x1588f3ccf02d054a,0x18e01c10c28812b0,0x3e53c8ea5c074455,0x35035e43de5cd4ea,0x6d9bc5e112235d7,0x22b27b5415ec9097,0x3f04f7aee8b5c473] (by decide) (by decide +kernel)
private theorem chk_c4_Hn {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η [0xc8b083857be94e0f] y*wordsEval η wD8 y+wordsEval η wB8 y*wordsEval η [1] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wHn_8 y:=
 kron3_eval η y [0xc8b083857be94e0f] wD8 wB8 [1] [] [] wHn_8 [0x43854318c6b545d9,0x7f732a2d00de6930,0x2982ba4f20e7f1fa,0x19ffc3ebb78bf9be,0x8b69fba900ba39,0x41373b19442aaea6,0x2d85ba1957b10cb9,0x540a7445cafea010,0xc0be2cdc0fcf96d,0xe85332cb7421ad8,0x3448444f6cddf119,0x58009bd0a910c89f,0x2adb74da1428014,0x10bb5516b215b35d,0x3013868921c214d,0x77179f19941f4660] (by decide) (by decide +kernel)
private theorem chk_c4_Cn0_16 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wCn0_8 y*wordsEval η wCn0_8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wCn0_16 y:=
 kron3_eval η y wCn0_8 wCn0_8 [] [] [] [] wCn0_16 [0x1101015411501005,0x0,0x144550410044555,0x0,0x5011101555441502,0x0,0x1111405450045541,0x0,0x55404401000001,0x0,0x141145145040001,0x0,0x105144500141151,0x0,0x4455555115504506,0x0,0x4044114114440442,0x0,0x555440415151105,0x0,0x45155155045045,0x0,0x1441141455445550,0x0,0x5500044501550552,0x0,0x4501411550110542,0x0,0x1555515444411415,0x0,0x1511540045550540,0x0,0x1040551115511111,0x0,0x4104455115411556,0x0,0x4114105455510502,0x0,0x405554500544154,0x0,0x5454551151101502,0x0,0x455151015551055,0x0,0x5014110050155046,0x0,0x1401504414015150,0x0,0x1105400410155505,0x0,0x55550104155404,0x0,0x104444150055514,0x0,0x414101014444510,0x0,0x4411401451144502,0x0,0x104445015100444,0x0,0x4544011510014542,0x0,0x14445505044154,0x0,0x4514154551110042,0x0,0x1500445505500104,0x0,0x1050445404154141,0x0,0x4444011145444153,0x0,0x1014400100100514,0x0,0x5144400140401053,0x0,0x5000114141550142,0x0,0x5140500450415517] (by decide) (by decide +kernel)
private theorem chk_c4_Cn0_32 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wCn0_16 y*wordsEval η wCn0_16 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wCn0_32 y:=
 kron3_eval η y wCn0_16 wCn0_16 [] [] [] [] wCn0_32 [0x5544005411410147,0x0,0x0,0x0,0x1050545500151451,0x0,0x0,0x0,0x1400555455114000,0x0,0x0,0x0,0x4445445150150142,0x0,0x0,0x0,0x1114000150045441,0x0,0x0,0x0,0x1050505451440540,0x0,0x0,0x0,0x1054040440554415,0x0,0x0,0x0,0x5444000100110553,0x0,0x0,0x0,0x5004544154405153,0x0,0x0,0x0,0x1410110055401440,0x0,0x0,0x0,0x1104440550111441,0x0,0x0,0x0,0x4044515441405152,0x0,0x0,0x0,0x1114110014444515,0x0,0x0,0x0,0x4404015051445116,0x0,0x0,0x0,0x4001010105411142,0x0,0x0,0x0,0x5015554100411113,0x0,0x0,0x0,0x5415411511154543,0x0,0x0,0x0,0x4145045554111452,0x0,0x0,0x0,0x4054404045151153,0x0,0x0,0x0,0x441141000015414,0x0,0x0,0x0,0x1054015500154541,0x0,0x0,0x0,0x545011541044401,0x0,0x0,0x0,0x501514155550114,0x0,0x0,0x0,0x5141014014155556,0x0,0x0,0x0,0x5555141150000447,0x0,0x0,0x0,0x1014010010040044,0x0,0x0,0x0,0x55154454554140,0x0,0x0,0x0,0x1551404144004410,0x0,0x0,0x0,0x5450445051005142,0x0,0x0,0x0,0x1055144445451410,0x0,0x0,0x0,0x4400544100544002,0x0,0x0,0x0,0x1101505544440105,0x0,0x0,0x0,0x4514414051105517,0x0,0x0,0x0,0x5015001544540003,0x0,0x0,0x0,0x4514040444440046,0x0,0x0,0x0,0x4444445111544447,0x0,0x0,0x0,0x4500504451011052,0x0,0x0,0x0,0x1441545450011141,0x0,0x0,0x0,0x1411001045514140,0x0,0x0,0x0,0x1450500504100445] (by decide) (by decide +kernel)
private theorem chk_c4_Cn1_16 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wCn1_8 y*wordsEval η wCn1_8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wCn1_16 y:=
 kron3_eval η y wCn1_8 wCn1_8 [] [] [] [] wCn1_16 [0x551415051414101,0x0,0x5055404545555456,0x0,0x4005400010005552,0x0,0x4411140100554016,0x0,0x1111141040440115,0x0,0x4544545111405017,0x0,0x1505501041540545,0x0,0x4415055405155157,0x0,0x4100501415111443,0x0,0x4145041504051043,0x0,0x551445414554011,0x0,0x1410500151015151,0x0,0x1141141141454444,0x0,0x1500450054045051,0x0,0x5545050051055,0x0,0x1500510454554545,0x0,0x4105414450401153,0x0,0x4441115541114503,0x0,0x5041515040400152,0x0,0x1505441040100415,0x0,0x140141000151050,0x0,0x5441155010051443,0x0,0x1144411040440410,0x0,0x55505044051515,0x0,0x1141114550115400,0x0,0x5515111051544146,0x0,0x4155501445151406,0x0,0x4445554145005502,0x0,0x500044444411110,0x0,0x5441405411050117,0x0,0x4051511514050106,0x0,0x110010101114151,0x0,0x5150551441011006,0x0,0x10140454505414,0x0,0x1505551510454415,0x0,0x1100514104010150,0x0,0x1115015451411105,0x0,0x540044100005541,0x0,0x1014154404045410,0x0,0x1540050415104144] (by decide) (by decide +kernel)
private theorem chk_c4_Hn_16 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wHn_8 y*wordsEval η wHn_8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wHn_16 y:=
 kron3_eval η y wHn_8 wHn_8 [] [] [] [] wHn_16 [0x4010445414044146,0x0,0x115044140151440,0x0,0x4515155411151512,0x0,0x4445000414145552,0x0,0x1544154010514440,0x0,0x110101405554415,0x0,0x5054100455015056,0x0,0x1041155540110455,0x0,0x4144415545145403,0x0,0x1504454001151451,0x0,0x401104515054015,0x0,0x5410500445014147,0x0,0x511504400105145,0x0,0x4511414000400512,0x0,0x545514500150554,0x0,0x1151045150505145] (by decide) (by decide +kernel)
private theorem chk_c4_Hn_32 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wHn_16 y*wordsEval η wHn_16 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wHn_32 y:=
 kron3_eval η y wHn_16 wHn_16 [] [] [] [] wHn_32 [0x4011441454441156,0x0,0x0,0x0,0x55510504444150,0x0,0x0,0x0,0x4514400550001047,0x0,0x0,0x0,0x5544451401100457,0x0,0x0,0x0,0x4010455041015107,0x0,0x0,0x0,0x145451054104140,0x0,0x0,0x0,0x1414104044111454,0x0,0x0,0x0,0x5515505450111107,0x0,0x0,0x0,0x5041454451410116,0x0,0x0,0x0,0x5004144545015007,0x0,0x0,0x0,0x1550014455054505,0x0,0x0,0x0,0x1151551515000544,0x0,0x0,0x0,0x1415444004045540,0x0,0x0,0x0,0x4404444041405116,0x0,0x0,0x0,0x400451005405405,0x0,0x0,0x0,0x4541145415540547] (by decide) (by decide +kernel)
private theorem chk_c4_Hn_48 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wHn_32 y*wordsEval η wHn_16 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wHn_48 y:=
 kron3_eval η y wHn_32 wHn_16 [] [] [] [] wHn_48 [0x4a79de5503edb08c,0x0,0x71ed44773d474b3,0x0,0x7ad65fba0ca8114b,0x0,0x717b345757f40a3b,0x0,0x15892b600711a55f,0x0,0x3a69d1150dfa3617,0x0,0x54855d99ec701f42,0x0,0x2248076ae3f9a813,0x0,0x6939f88161959df1,0x0,0x6dc36a042abda739,0x0,0x52af79b96225ba5f,0x0,0x348987488664961b,0x0,0x57b40a8dec32d02c,0x0,0x3e43952970ff63d6,0x0,0x7f539499ef6f6a32,0x0,0x4dc9e7fcd91c4088,0x0,0xf531edbb90578ef,0x0,0x9b42bec341ac068,0x0,0x136e52a270872549,0x0,0x3cd1b9e4d7ed26cf,0x0,0x10b153db4e4fca0b,0x0,0x37af715ffa5efe71,0x0,0x1484b50ec890877b,0x0,0x3f1632a558268d83,0x0,0x7e441a54beb23f73,0x0,0xfc2a09e86a029a3,0x0,0x4eb6bfd9e1506327,0x0,0x44b30641d17029bc,0x0,0x466b91c144a5741f,0x0,0x7ad0c290c56bb34b,0x0,0x76e2e523791bd2bb,0x0,0x252845b7ccc225ec,0x0,0x9c1af8e5a4edb12,0x0,0x95a423a47709405,0x0,0x2d847352340473ef,0x0,0x564b2e8e23e16a95,0x0,0x173689261363e033,0x0,0x7963b9727f6729ff,0x0,0x42c085cb87a3df9a,0x0,0x5484fca6f0564b0d,0x0,0x378ea8013c9e3595,0x0,0x5d0520d2ffe4d17e,0x0,0x3577e3b149180f52,0x0,0x73361bcb89be1a86,0x0,0x16de8b6c5d3c584f,0x0,0x429645f35ad3153f] (by decide) (by decide +kernel)
private theorem chk_c4_T2m {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wHn_32 y*wordsEval η wCn1_16 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wT2m y:=
 kron3_eval η y wHn_32 wCn1_16 [] [] [] [] wT2m [0x1b18cfae98bbf9e4,0x0,0x1a005e2c80795586,0x0,0x451211aa22b68367,0x0,0x53c800279718bb18,0x0,0x66c62e7121776206,0x0,0x47579ba3daa25f7d,0x0,0x1daadee78229adda,0x0,0x2545120664dd4341,0x0,0x35107b46b95928f6,0x0,0x17d14d8ea4d7abb9,0x0,0x1389f743ff8929c,0x0,0x560d8f56d02fb842,0x0,0x7ba26878d92213fc,0x0,0x66390602c5c1116f,0x0,0x150dd70b5657cab0,0x0,0x1fd8a2bdc699e42,0x0,0x1273d3217ce54894,0x0,0x27893dc263249b6f,0x0,0x426e9e8ca309349b,0x0,0x3be85587a9e8e833,0x0,0x4896e33d25a85240,0x0,0x74a1e47c2d00490c,0x0,0x35befba619d85df1,0x0,0xfe534566de07fc7,0x0,0x754b059b8b3a948c,0x0,0x13abfeb981426842,0x0,0x4fc1efd7e358ca37,0x0,0x4033013d9eaf5ac,0x0,0x2cdac32c8e294fe5,0x0,0x429b8366d3bb676f,0x0,0x3e4a367b7eee83e7,0x0,0x2bf0b1997c2766ea,0x0,0x5f578e4539dcce67,0x0,0x537e6e404c0b72e6,0x0,0x6ecc2533b5096101,0x0,0x484d82c0f36805a8,0x0,0x7eee782c2e6eb4bb,0x0,0x6750aa5da0fa9845,0x0,0x5932ca86142e8200,0x0,0x25f212b6c23706e6,0x0,0x45a8ad0514a78b2,0x0,0x37bbb6a4e5f2017c,0x0,0x3e71535d067ea90c,0x0,0x4a1afca075741ff3,0x0,0x7e55035ef0ef0088,0x0,0x339d0ae79818786,0x0,0x2252481c37072a73,0x0,0x2b1ffff1fa86e052,0x0,0x28e057e7238b78ba,0x0,0x348ebf71b0130241,0x0,0xbe991053ae3b22,0x0,0x3d3bcec460218db9,0x0,0x5ba41cf98c5d5f96,0x0,0x7b70be9df8d719b1,0x0,0x64534a502b8eaa1c,0x0,0x4fab97bd9f6e3798,0x0,0x38b99d1ecdc55672,0x0,0x1e5789f8817dc01c,0x0,0x5b8d318d8e8f75b5,0x0,0x2fd0568f67a9ca55,0x0,0x1c58502e9de59289,0x0,0xac2b183de224795,0x0,0xcc6c4079c3733bd,0x0,0x4f920979be83cbcf,0x0,0xfb19b385baa3082,0x0,0x309b9ebddb3fc9b,0x0,0x6c724576790fbfc3,0x0,0x12054aac752afef6,0x0,0x6a6ea6e323fcaa76,0x0,0x7c44d6b776e164be] (by decide) (by decide +kernel)
private theorem chk_c4_T3m {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wHn_48 y*wordsEval η wZ8 y+wordsEval η [] y*wordsEval η [] y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η wT3m y:=
 kron3_eval η y wHn_48 wZ8 [] [] [] [] wT3m [0x2cbb1f8828a2af9e,0x2c1ca7bec05628e5,0x641039ca27914b23,0x43f8ab2496e482bc,0x47f9bf0bc189e820,0x2ad477cb6371c918,0x30d5285bda4866cd,0x51ec410a5c299b2b,0x63d19779afee6be5,0x62cbd38897ddab0f,0x57dce6a93d7b3b70,0x39baeabcaf0f8820,0xa9a1ee644b6fcf9,0x440072620ebdf2db,0x5176fbfa7380a20,0x692334744541c2ad,0x7405d8c205abb4dc,0x2fe5dc7821263575,0x5719a697a9abeb6b,0x9042f897da0527a,0x342b67b8d4de3db0,0x64c3797907945803,0x5b690d4d95b04d20,0x4090cb31d30fd7ea,0x53f8a07b41e06b37,0x604ef96a910667b3,0x6af1eb09c0d464d8,0x5672578e79625f52,0x654f84e7ccbb3ed1,0x5c9cf55def2f3ebc,0x6488f85188b0c42c,0x172d858b7b911865,0x480ed911dabe56cc,0x78f77a5f6e659d52,0x32086cae5e5116ee,0x312f3c502dae5db6,0x2a8db8754d22a7f4,0x25d91398e0ffb4f5,0x22efc621e04a0944,0x787bfd15cf771f63,0x26a20b3852146231,0xe1b66d6ac99c763,0x262a89a5efe802fa,0x2be451b765a976f9,0xd9098f90610752,0x74c2eae77ff3b5f7,0xe28de270c5bd674,0x1ccf9b81113ee37a,0x646e707ccd3ef9b3,0x2e3eaf4beab41993,0x1b21da2100819e72,0x36d43887f68fc3a5,0x43aad95f514d8298,0x7fb3cd9bb801468b,0x4842154bc91fa5f3,0x2b157a5b12c9dad7,0x3423ea1765b8d498,0x315d625c493848b3,0x32bdb79d3323672c,0x45ebf56194ac921e,0x7c478fd89713544d,0x4945bb1d72ece688,0x437759a7a5858052,0x5192d2765fca39f1,0x152b04e676676162,0x7f6f45160255dd77,0xa40e72b3e2902e9,0x28364ee02a5498d2,0x6ae0141793f9b506,0x75064a0bee716038,0x562b9c09bd6b3702,0x9a68baad67543,0x4b65e3643ee7f0af,0x2e1062a459302833,0x3b6ff3c1f55bf504,0x12161b9d1693fe90,0x6f3c417aab474cd9,0x73a848e8c6eee54b,0x2cdf843f8b6ca8c1,0x4d6698c156296a18,0x4849df15a61a9ce4,0x4b8032c907fa7f53,0x2cc3387e1d9c11eb,0x28e5faa3cd4aeb86,0x7f589e2dfed160e0,0x5ff892e49ff1dbaf,0x26979d3b82fb1f1d,0x57211c049ec7fe85,0x10d3f032bd7ebf77,0x2f691d67ceb85530,0x4ef6e065c92aeed7,0x6126be3d99b65fbf,0x3f5978a063a42f39,0x6d16d824b6301092,0x6f0bff24f12d8c1a,0x6c8807a923c07214,0x24aa9e42fba62994,0x3fb0b956268682aa,0xa522074d9d2f24a,0x32c85da96a7e59ca,0x1ea05fd054301843,0x3f5c0ef756489c86,0x3095540f13aa2b08,0x1e40b9dca8d50df,0x23071e9bbe4e56b8,0x3e303be45d6e5a4d] (by decide) (by decide +kernel)
private theorem chk_c4_Eq2 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wCn0_32 y*wordsEval η wD8_3 y+wordsEval η wT2m y*wordsEval η wD8 y +
 wordsEval η wT3m y*wordsEval η ws2_16 y=wordsEval η wEq2c4 y:=
 kron3_eval η y wCn0_32 wD8_3 wT2m wD8 wT3m ws2_16 wEq2c4 [0xc181085040e4cae,0x20078260e1116ff5,0x1d86a4dbc913bba9,0x37b95798644b7e65,0x46792e45c34886f8,0x4d0c451712535df2,0x5f4d55b6f370b916,0x53d5bcface3017b3,0x6a01c6848db5276f,0x7ce2e6eaae2c4ba,0x42d8130bc6f72fd0,0x2c8ba8068c365d95,0x52d121a0b883e66f,0x4e0b5cb78fb5ee74,0x432253db4943f633,0x11c3fa1fbfc1bf47,0xdbf9d7590e09e3d,0x2a66e25b068cc372,0x54003f26ead94fd,0x21c348a3ec3d5911,0x2fd786fbd586782,0x25063e5ca4a79b9a,0x36c5ab2bdd1a82ca,0x2c8e37a1a9b49923,0x26649a32c861913,0x3b6df23b0347e02a,0x41dd17e17d9b8873,0x656f46d2af205a1c,0x7a0ea1314d932989,0xb589385fb31b70f,0x6aac3dbfd28c7670,0x1087f35fb4083c23,0x10835d97cd0d628d,0x6fb88f29fa233e40,0x25fa9a2c8304d952,0x22f136d47122c6c9,0x20ca9d914c3ac641,0x23ab5236f40ae4f8,0x20b502e52a2b57f0,0x181490aac02f1f74,0x37d988ba08f119e4,0x516462108f5fbd89,0x35e9e01822acdac0,0x4ff02b20c1478c3b,0x32f0d6a5ec34db4a,0x4b8399adf01aaa5,0x6fb1be1088a807c2,0x4c0a05e124acebc6,0xf6705ef22dc59cc,0x600fa22bf8ace01f,0x6f1f577ecae2d1f1,0x38de360a977282ec,0x40bebdac8a8d5eb7,0x3fb57cdfc4265d73,0x15f4ad1446f12877,0x78c33f8166bbab4c,0x34dcdd89307adca7,0x268519189b723e74,0x608bd8c87af8ddf6,0x7b4db7fbfd486611,0x1ed36e05905d5d47,0x103e1da9158f1c6,0x6f431a07fb9293b,0x11d8182786f321cc,0x708fa820becc0537,0x48d8f786dff83d7f,0x1993847f969cabb0,0x29df8ab994d5791b,0x6c6a64b6537c6280,0x34825c57eabd955c,0x59458c59cef73f0b,0x669554fde27362bf,0x31814804734175a1,0x2e03dd437da51c8e,0x2d12a26ef035b314,0xd9229795f4050ca,0x422a7134b7a24d09,0x2a36fbbd3231cd48,0x4ec95b3f8504c405,0x2c15829c7a66df7e,0x1ef439c4e80691f4,0x5bc618134d61764d,0x1a82b14c987ee178,0x782e7338ae254507,0x4df383f9936e11dd,0x3de80e1aab8aeb8d,0x37480c32aa480a0b,0x58c396e6f17feee3,0x507b76afd8fb3af7,0x2c46cddce353593f,0x240fea37f1c2ee9e,0x3ca9a2f82658e05c,0x35a825dc340bb618,0x4958a30c3b01a5e0,0x4e6a588d92a7783e,0x5ec853b9542ae3f7,0x77627e97ad0e2101,0x405260e0ce094cbd,0x2218900044ba7653,0x54f1cbadb8a7ba31,0x50171f86dec608fa,0x741cdf2bc491360b,0xf0129e24af8f9da,0x16550ebb020908d7,0x5eb99f21e190de64,0x7c4e9f24b28e6bf2,0x20033a1178ad530d,0x85e97ea46392821,0x389802cef3777331,0x3ef165d5d8afaedf,0x36773d9b1ecba2d4,0xb19b25f37977424,0x76e0d2bb8b62b76a,0x7baae0667df8f8e,0x24cc8b6bd93fab57,0x1118c733e913ec8c,0x1a6ad699fa7218e1,0x9c3a7252507c059,0x38a33391398781fb,0x5b9be53d1d89ab1,0x26da7d9fb46d10b0,0x4397290d3e64c3cf,0x5d95ccbc5373d731,0x342631a58206a47f,0x604484e4b2373594,0x2fe5a2a8bdbc6729,0x621f62967b1a995a,0x77a48451977fc26d,0x2221505c1715594b,0xc671b3215f217d1,0x446107d6901dc743,0x750fa31d11160b78,0x315404203db8dc89,0x5952d81d56a7ab04,0x22560b626a052ebf,0x7832b4894cfd330,0x31b7d38dd22a6594,0x4d54de1bcb2ce624,0x2dd1ed0a354d267f,0xe68fbaff44abddf,0x3b19a1faa43a226b,0x14f4530f6fc4eb11,0x558e3d56fd17bd13,0x7bfddf17f5d41e1,0x62a0de5d3af63a18,0x722415435ec54bf7,0x1d6a65f69112892c,0x361c1a7bf77fbdc8,0x67bb0f2c1d01ac1c,0x7e85dc836e6b7afb,0x690af4d905f5bdec,0x45334cbb91d5044e,0x62088c7df725ee91,0x2c4d1b9ea983146c,0x698c82880a8b180f,0x670965d129731c9,0xbc9f8653cec2e39,0x426bb0910f9d9a47,0x45932d8959558798,0x6171a82c6f81c339,0x7707555619db079b,0x6fc9688aff5d714a,0x51af9d5a77ecdf8e,0x549e0acb2612939a,0x2c24a9579c4f1bb8,0x14b1992463bea4d4,0xab76c45232ada91,0x7528b0cae9cfbb59,0x665dc707289f15d,0x4e2d0d448bb1af78,0x5a96a63b6837f302,0x6943528cd66642f7,0x356d017dcbf749c0,0x60fe0092cb0ce3fa,0x2502179072ad2a26,0x4f48a768ce27864e,0x3f9b2629e3b08f42,0x5057b6bdb07b7365,0x60a34f0016f5bbce,0x402ffbe49387bd4a,0x2edaaaf99ce975f5,0x1e48759a4d60314a,0x7c072053a83469ab,0x3f3389d90102d35f,0x73adfbecf1773a81,0x14c7a6b901f4597e,0x669ed224cf0fe17,0x3f679e15c988b5e3,0x340c33b83e1abde5,0x1b9f9e5c5ca655bd,0x36643f0ed9c34598,0x66a08bed10834cf1,0x20b4970171d43234,0x19dd0f6c49fac00f,0x234ef51b2d93c912,0x1db7e7f68590eb14,0x13c1cfdad1ee0241,0x484d461308946d42,0x50b120e24a1435aa,0x2397fe045c30a9bd,0x1ba8788a5c0f8df0,0x1613616b63c8b3bf] (by decide) (by decide +kernel)
private theorem chk_c4_bez {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (y:F) :
 wordsEval η wU4c4 y*wordsEval η wEq1c4 y+wordsEval η wV4c4 y*wordsEval η wEq2c4 y +
 wordsEval η [] y*wordsEval η [] y=wordsEval η [1] y:=
 kron3_eval η y wU4c4 wEq1c4 wV4c4 wEq2c4 [] [] [1] [0x2d73d17f3aa7163d,0x4d424cea1a6c9235,0x2e67820c5f0489ce,0x3236121120e749d7,0x7673c983ac1065c2,0x1a294357417325d0,0x6967cfa669215ecc,0x1e2a7066900a2fe2,0xe1ca597c493d9a2,0x1c62a5f903a4a303,0x481d6f2b3a36dcee,0x3c829be0c8e4757a,0x1b727c4cb8d2db9d,0x558e0632e8295c37,0x7fbedfbd8f332a20,0x7c45143a64dfb36b,0xe757959da1ec32a,0x3c10aefba796fd2,0x43b4a547ccaaa70d,0x6efbd86de7be7435,0x836a93f772ff757,0x4869ba78613edbff,0x9be8778b42642a9,0x74c7bfb3709c710c,0x1abdccea4f870e27,0x60d86041aa2f3644,0x763192c690a7a20a,0x3570ee937b988c2d,0x4e354d23a5fe1b41,0x77ff4b46d2a97d35,0x7bef8db94de8a7e6,0x548e11cd87bfa3f,0x243760f37e62ecbd,0x214059ced447c263,0x38149d8c2403c549,0x167e4e9fdfaf3bd1,0x7f61e5c138374c67,0x2ebe0c57cc1a2e85,0x657576d07c5bd1dd,0x60e4ca8167871f38,0x482d4f787bd41065,0x1f7ebca5a41ae6f9,0x369878168ea73c8c,0x12f50f53fad1bb98,0x5d77e8ce59c262dc,0x2c0f8d66e2014c61,0x235fcbd4cae6303,0x60d8b7001bf8a33,0x3f560e0ff69a9f82,0x468398ed4d1db6cc,0x18f82a40302800cf,0x2f438b51de30888f,0x6593c77df55d2b3a,0x721ca8594956709e,0x1dc9cacc52a71697,0xec055505d1c27b0,0x4794132f1346486,0x30fb6207fc8336bc,0x279500ea31c40672,0x17de45548b8911b7,0x645798589e927ebe,0x3ed5267bcf0ea839,0x6dc7db969daf4aa8,0x701e64fa48965f15,0x3214d7ec9981817c,0x2c49a13d09817857,0x5690ca79bfd6e014,0x54792222b56950ca,0x6e428864de4a9d27,0x6a271051d34608a9,0xbba2c1e1ff14953,0x5f771f8c55dc7f6b,0x1648741e6925cf39,0x7621ffc42ffeac28,0x16398effb0456557,0xbe3e71846284185,0x11c0871cce7c4e26,0x1b036fb8e64e661e,0xb86c9588edde2c1,0x7bb4605018b4178a,0x347eeb38c922f0da,0x564a73aa59353448,0x64c3e250a23b9ca6,0x7b765561ed8a654b,0x680bb18e5baba879,0x627f31f738a44e2d,0x12837ad5a8e8b451,0xc072dce54b265ea,0x59f823bccbf95613,0xc5fa04acc45eb97,0x510567d0acbbfc1b,0x1dbc09d12fa11d1f,0x2ae4efde02557c50,0x2bf27d866361e3e7,0x27d86656c777420e,0x6b667b0e72bc8418,0x47d4e8166cf199aa,0x6403239d768f0f42,0xcabcc3f5b4a58d5,0x7c1878147ea245d9,0x7a7766b0d68b29b9,0x54501f9f7a2a341,0x5cd527cbb65918ff,0x2cc1640370126278,0x490152c3f59712b1,0x6662a2e4959dd8d7,0x1243b6bd52aaf9f3,0x4cc195f2b838b194,0x63c7ec965ae4c14,0x6456416c988cc0bd,0x615418b835d27134,0x69e25a3e88ed82bd,0x6d1c0280d160b4df,0x3bda2a25d6708075,0x283811983e094214,0x4c99a54f5d07192e,0x40561453e3bc8cff,0x59984f5de2e31a02,0x4d85e4ef1860b591,0x294476d7a04bcbf4,0x53a4eaac7f23d96f,0x421253bd8edbec94,0x742606c8fe21d1c4,0x4eb71a83bf54c01d,0x582b6edafef3e8e1,0x7ab726a6ace775d5,0x3e31feeabbb69ff1,0x2c52c68690659bf7,0x7f805595ad6060db,0x6a5e48003ef01574,0x251d17306d097c00,0x51ee499951a67d8c,0x3b4cde491d07d123,0x7312c5ef29dbe27c,0x50976e025ad98297,0x41377bd3f08d3dd0,0x60db4398dad8230e,0x753c96ad3d4225bc,0x708973aecfbb8340,0x5a408539fbf72e40,0xc439e05f5c35cd0,0x756f60efd4e25314,0x32926e06c4db91a9,0x31761f904dab8af5,0x63ac3fc1408246a7,0x521b2613eda8b45c,0x3e2dc34bb80fcc32,0x5cce19c4bf4fd44d,0x76ead57fc2e8c62b,0x5d0c591858fa7c5f,0x40537fc6941e7ab1,0x253be1fd2d917984,0x4007f4478a80be7a,0x657d4323f1cab4ed,0x5715dce23439bcc3,0x6234faa9a68b7318,0x193466b0061e6bc4,0x726502dc22b8600b,0x7a1877f0bbe6bf35,0x2979842d4f6fade6,0x7f58e82d209f87ca,0x605bbecf84c069a2,0x4e1556223063d4c6,0x13e1eff50219dbef,0x4a4de247f2d9eaa9,0x1e1ca0de0cd717cd,0x6a97397404d02d1,0x48316d3d38b1613f,0x692a98e38b82c15a,0x64a4838ccb28382c,0x11166f4355c947dc,0x387adf254c521b68,0x4e22b2c1bc665607,0x1c380cc11cc6fb8d,0x78dac63694b82e7,0x772c4758a04e369f,0x6faff48a2d1dff6a,0x4e943d5a24c7c204,0x46ea74755fdd3a49,0x3e8fe3598cedc879,0x7fd95b8b6a4eee9d,0xee66813a0b64d3d,0x49954f235eaa00e2,0x4c7640681f19e7e,0x4db8c8836c559e33,0x6be9a6a70ca8228,0x78c12a5ef107e788,0x2eefb86e4d437538,0x35eaecffd009dbb8,0x67dab8eb6dda3456,0x45cc05c45f7e187,0x56742dfacd5b40ec,0x1f7fd0f4f23c0e81,0x45bf5ec5e93c30e2,0x1335e46d1caa43a7,0x13811e3b004ee3b,0x5b172cd11e6aaeb9,0x6aa746f8bc740f5c,0x2af59e68174c0e97,0x5c2e4a71e5e3d6c8,0x50dfa8174ba0c29a,0x26e82a93ad147bcc,0x1f372984f33f4391,0x2874c0a6578acabb,0x50dd106dbc5226f5,0x3d5e33c13f1c817e,0xa14206d8eaa2c6d,0x6a963c46a1ba250d,0x2476ad9588fad354,0x36abb8e6762e7327,0x36cd35329e060872,0x2533b3c7549647c7,0x3c96c366ad3fb376,0x2550627a9c390ad8,0x384f42ca1d8a8ce3,0x55d0dc354cd9484f,0x5322255aab71e9d5,0x6051adffce7d86d5,0x5a35fad4cbeb58a6,0x1091d7a5c7315488,0x6f2a2ce9ce55ffac,0x6c146aef3a120f26,0xda50a2002780b62,0x66c8bce369676195,0x128bbb1c80dee8d8,0x734ad2f7544820c8,0x6cf89af3fc109330,0x4f4d3a3353d593b5,0x2653b5b4bd2a78ca,0x4d0c5ef6c84d7c33,0x4a338d210859a02,0x39163aa45a19e3e9,0x367602b45eef7f3e,0x36381d5b053b120a,0x7b8c4e87e1355f34,0x71d0c955c78218d8,0x761e258243499303,0x31065028ce03f99,0x51851da413f1f2dd,0x3cb4bc2c3dacb3aa,0x30e23252ac287a3b,0x43466dc5a2b4d734,0x7879a54392bc0293,0x5817406ccc669f1d,0x54612423e6282d42,0x3cb849e15a04b289,0x507cee5f69e0c3cd,0x5523c35d59870af0,0x776e0de308177d6e,0x2ea24e38023ec254,0x7d913d5ef3bd5a6c,0x1778e1dd94846fc3,0x2192e5a9eb3650e2,0x6403ee225b837210,0x6f8e77ce1140e422,0x3bf54d9f624113ee,0x3b644685623bbf36,0x1c6fe713446d3ef8,0x3d4d8912be54d621,0x848568e2d463a34,0x4c7c13451c189f9b,0x738e046ff44431b2,0x1fa9f416eb246ebf,0x6412ffbd83d2d091,0xaf171546997ca8f,0x20dbd983598ac737,0x57ccdb274c6ce2d2,0x3d1b014cbf1d16b4,0x28ad4e553175a1e7,0x6637ce7c59cf3f93,0xeb331aa05026e39,0x41c624a662d55785,0x201b7462469962c0,0xe7cc5573693c4a,0x6cc94f719e301548,0x3aa6a78b9c29b04,0x34652555388eb878,0x22344e33bb8d44a9] (by decide) (by decide +kernel)
def ckEff:BF64:=(atIndex cok32 0) ^ 128
def hStar:BF64:=coj32+ckEff*cor032
def c1Const:BF64:=1+ckEff*cor132
private theorem bf64_consts :
 elt 0=0/\elt 1=1/\
 ckEff=elt 0xbff00d8b39d6481b/\hStar=elt 0x12c2542803aeb57c/\c1Const=elt 0x2312fb4e54ba887e/\
 com32=elt 0xbee1b3f3b50da2d5/\con32=elt 0x1341ff9970da57a0/\coh32=elt 0x72806806db37ae3c/\
 atIndex coT32 5=elt 0xf6930360043a3c2b/\atIndex coT32 4=elt 0xc81bcd8547a4f32a/\
 atIndex coT32 3=elt 0x3693c979cb4f5e71/\atIndex coT32 2=elt 0xcd4fbc9f1bcf7807/\
 atIndex coN32 4=elt 0x641eb5a1dc4f12d3/\atIndex coN32 3=elt 0xa6c24e91b9e37ee5/\
 atIndex coN32 2=elt 0x1a96a7b000e669e9/\
 (atIndex coV32 3*atIndex coT32 4+atIndex coV32 4*atIndex coT32 3)=elt 0xb1552ba41870080b/\
 (atIndex coV32 3*atIndex coN32 4+atIndex coV32 4*atIndex coN32 3)=elt 0x360473286eee54c5/\
 (atIndex coV32 3*atIndex coR032 4+atIndex coV32 4*atIndex coR032 3)=elt 0xb030f6ef883d521f/\
 ((atIndex coV32 3) ^ 3+atIndex coV32 4*(atIndex coV32 2) ^ 2)=elt 0xf64e70d2fa40a1d7/\
 (atIndex coV32 4) ^ 2=elt 0xf164944321c5b6fe/\
 (atIndex coV32 4) ^ 4=elt 0x31b8da79fa5e562/\
 (atIndex coV32 3) ^ 4=elt 0x8992a2c604fdc340/\
 ckEff*atIndex coR032 4=elt 0x2cba54116a9514fd/\
 ckEff*atIndex coR032 3=elt 0x85003ff4678956c7/\
 ckEff*atIndex coR032 2=elt 0xe45f2b5c589ab8e7/\
 ckEff*elt 0xb030f6ef883d521f=elt 0x39abc1a2836afa56:=by
 decide +kernel
private theorem bf64_consts_c4 :
 (atIndex coV32 4) ^ 8=elt 0x412259a0937cb9c3/\(atIndex coV32 3) ^ 8=elt 0xc6cd8e3bfc6e6186/\
 (atIndex coV32 2) ^ 8=elt 0xb1f9a8f41c1c47cc/\(atIndex coV32 1) ^ 8=elt 0xf8accd176f8f41eb/\
 (atIndex coV32 0) ^ 8=elt 0x249b2e1db9f949b3/\
 (ckEff*atIndex coR032 4) ^ 8=elt 0xc0a4a1683376deb8/\(ckEff*atIndex coR032 3) ^ 8=elt 0x841baa67e30a0725/\
 (ckEff*atIndex coR032 2) ^ 8=elt 0x10236829ee7c12d5/\
 (atIndex coW32 3) ^ 8=elt 0xc3a132e41e25d8ae/\(atIndex coW32 2) ^ 8=elt 0x30048a2c69f1a0b9/\
 (atIndex coW32 1) ^ 8=elt 0x919d5bb25a2f5715/\(atIndex coW32 0) ^ 8=elt 0xc83bf6a1fa960d11/\
 (atIndex coT32 1) ^ 8=elt 0x1d7e8695b4634183/\(atIndex coT32 0) ^ 8=elt 0xc9b53cd964464e9/\
 (atIndex coN32 1) ^ 8=elt 0x4d82e84db9bc39f/\(atIndex coN32 0) ^ 8=elt 0xc615b7b9f8dc18e1/\
 coh32 ^ 8=elt 0xc8b083857be94e0f/\coh32 ^ 16=elt 0x6383e347d025c1bf/\
 (elt 0x841baa67e30a0725*elt 0xb1f9a8f41c1c47cc+elt 0x10236829ee7c12d5*elt 0xc6cd8e3bfc6e6186)=elt 0xa826caf61d4c7c47/\
 (elt 0xc0a4a1683376deb8*elt 0xb1f9a8f41c1c47cc+elt 0x10236829ee7c12d5*elt 0x412259a0937cb9c3)=elt 0x25ab474ecebe5694/\
 (elt 0xc0a4a1683376deb8*elt 0xc6cd8e3bfc6e6186+elt 0x841baa67e30a0725*elt 0x412259a0937cb9c3)=elt 0x9266172ec17394dc/\
 (elt 0x841baa67e30a0725*elt 0x30048a2c69f1a0b9+elt 0x10236829ee7c12d5*elt 0xc3a132e41e25d8ae)=elt 0x595174694217ec6d/\
 elt 0xc0a4a1683376deb8*elt 0x30048a2c69f1a0b9=elt 0x3127d29c816015ac/\elt 0xc0a4a1683376deb8*elt 0xc3a132e41e25d8ae=elt 0x217053dae11f568/\
 (elt 0xc6cd8e3bfc6e6186*elt 0x30048a2c69f1a0b9+elt 0xb1f9a8f41c1c47cc*elt 0xc3a132e41e25d8ae)=elt 0xd47272db234a2f47/\
 elt 0x412259a0937cb9c3*elt 0x30048a2c69f1a0b9=elt 0xadbf2eb6617f34c7/\elt 0x412259a0937cb9c3*elt 0xc3a132e41e25d8ae=elt 0x23a69074e435db08/\
 (elt 0x412259a0937cb9c3*elt 0x595174694217ec6d+elt 0xc0a4a1683376deb8*elt 0xd47272db234a2f47)=elt 0x4e799525817a581d/\
 (elt 0x4e799525817a581d) ^ 2=elt 0xf71cd499cbeb6ce1:=by
 decide +kernel
private theorem wordsEval_nil {F:Type} [Field F] (η : BF64 →+* F) (y:F) :
 wordsEval η [] y=0:=rfl
private theorem wordsEval_one {F:Type} [Field F] (η : BF64 →+* F) (y:F) :
 wordsEval η [1] y=1:=by
 simp only [wordsEval,bf64_consts.2.1,map_one,mul_zero,add_zero]
private theorem wordsEval_sing {F:Type} [Field F] (η : BF64 →+* F) (w:ℕ) (y:F) :
 wordsEval η [w] y=η (elt w):=by
 simp only [wordsEval,mul_zero,add_zero]
private theorem wordsEval_quad {F:Type} [Field F] (η : BF64 →+* F) (w0 w2:ℕ) (y:F) :
 wordsEval η [w0,0,w2] y=η (elt w0) + η (elt w2)*y ^ 2:=by
 simp only [wordsEval,bf64_consts.1,map_zero,mul_zero,add_zero,zero_add];ring
private theorem wordsEval_z16 {F:Type} [Field F] (η : BF64 →+* F) (w:ℕ) (y:F) :
 wordsEval η [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,w] y=η (elt w)*y ^ 16:=by
 simp only [wordsEval,bf64_consts.1,map_zero,mul_zero,add_zero,zero_add];ring
private theorem wordsEval_wGT {F:Type} [Field F] (η : BF64 →+* F) (y:F) :
 wordsEval η wGT y=η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3:=by
 have hc:=bf64_consts
 simp only [wGT,wordsEval,mul_zero,add_zero,<- hc.2.2.2.1,<- hc.2.2.2.2.1,<- hc.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.1]
 ring
private theorem wordsEval_wG1 {F:Type} [Field F] (η : BF64 →+* F) (y:F) :
 wordsEval η wG1 y=η hStar + η con32*y ^ 2:=by
 have hc:=bf64_consts
 simp only [wG1,wordsEval,hc.1,map_zero,mul_zero,add_zero,zero_add,<- hc.2.2.2.1,<- hc.2.2.2.2.2.2.1]
 ring
theorem cert1_contra {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) (α β : F) (hα : α ≠ 0)
 (h32 : η (atIndex coV32 4) ^ 2 +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 5)=0)
 (h16 : η (atIndex coV32 3) ^ 2 +
  (α * (η hStar+(β / α) ^ 2 * η con32)) * η (atIndex coV32 4) +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 4) +
  β ^ 2 * η (atIndex coN32 4) + α ^ 2 * η ckEff * η (atIndex coR032 4)=0)
 (h8 : η (atIndex coV32 2) ^ 2 +
  (α * (η hStar+(β / α) ^ 2 * η con32)) * η (atIndex coV32 3) +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 3) +
  β ^ 2 * η (atIndex coN32 3) + α ^ 2 * η ckEff * η (atIndex coR032 3)=0) :
 False:=by
 have hc:=bf64_consts
 set y:=β / α with hy
 let z:=α⁻¹
 have hβ : β=α * y:=(mul_div_cancel₀ β hα).symm
 have haz : α * z=1:=mul_inv_cancel₀ hα
 have hGT:=wordsEval_wGT η y
 have hG1:=wordsEval_wG1 η y
 have hGTT5:wordsEval η wGTT5 y=η (atIndex coT32 5)*wordsEval η wGT y:=by
  have h:=chk_c1_GTT5 η y
  simp only [wordsEval_nil,wordsEval_sing,mul_zero,add_zero,<- hc.2.2.2.2.2.2.2.2.1] at h
  exact h.symm
 have hG1sq:wordsEval η wG1sq y=wordsEval η wG1 y ^ 2:=by
  have h:=chk_c1_G1sq η y
  simp only [wordsEval_nil,mul_zero,add_zero] at h
  rw [<- h];ring
 have hK2:wordsEval η wK2c1 y=
  η (atIndex coT32 4)*wordsEval η wGT y + η (ckEff*atIndex coR032 4) + η (atIndex coN32 4)*y ^ 2:=by
  have h:=chk_c1_K2 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_quad,hc.2.1,map_one,mul_one,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [<- h];ring
 have hR1:wordsEval η wc1R1 y=
  η (atIndex coV32 3*atIndex coT32 4+atIndex coV32 4*atIndex coT32 3)*wordsEval η wGT y +
  η (ckEff*(atIndex coV32 3*atIndex coR032 4+atIndex coV32 4*atIndex coR032 3)) +
  η (atIndex coV32 3*atIndex coN32 4+atIndex coV32 4*atIndex coN32 3)*y ^ 2:=by
  have h:=chk_c1_R1 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_quad,hc.2.1,map_one,mul_one,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [<- h];ring
 have e32:z ^ 2 * η (atIndex coV32 4) ^ 2=wordsEval η wGTT5 y:=by
  rw [hGTT5,hGT]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h32 +
   ((η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) * η (atIndex coT32 5))*(α * z+1)*haz
 have e16:z ^ 2 * η (atIndex coV32 3) ^ 2+wordsEval η wG1 y*z * η (atIndex coV32 4)+wordsEval η wK2c1 y=0:=by
  rw [hK2,hGT,hG1,map_mul]
  rw [hβ] at h16
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h16 +
   (η (atIndex coT32 4)*(η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) +
    η ckEff * η (atIndex coR032 4) + η (atIndex coN32 4)*y ^ 2)*(α * z+1)*haz +
   (η (atIndex coV32 4)*(η hStar + η con32*y ^ 2)*z)*haz
 have e8:z ^ 2 * η (atIndex coV32 2) ^ 2+wordsEval η wG1 y*z * η (atIndex coV32 3) +
  η (atIndex coT32 3)*wordsEval η wGT y + η ckEff * η (atIndex coR032 3) + η (atIndex coN32 3)*y ^ 2=0:=by
  rw [hGT,hG1]
  rw [hβ] at h8
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h8 +
   (η (atIndex coT32 3)*(η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) +
    η ckEff * η (atIndex coR032 3) + η (atIndex coN32 3)*y ^ 2)*(α * z+1)*haz +
   (η (atIndex coV32 3)*(η hStar + η con32*y ^ 2)*z)*haz
 have hP1:wordsEval η wP1c1 y=0:=by
  have h:=chk_c1_P1 η y
  simp only [wordsEval_nil,wordsEval_sing,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [<- h,hR1];simp only [map_add,map_mul,map_pow]
  have hcomb:z ^ 2*(η (atIndex coV32 3) ^ 3 + η (atIndex coV32 4) * η (atIndex coV32 2) ^ 2) +
   (η (atIndex coV32 3) * η (atIndex coT32 4) + η (atIndex coV32 4) * η (atIndex coT32 3))*wordsEval η wGT y +
   η ckEff*(η (atIndex coV32 3) * η (atIndex coR032 4) + η (atIndex coV32 4) * η (atIndex coR032 3)) +
   (η (atIndex coV32 3) * η (atIndex coN32 4) + η (atIndex coV32 4) * η (atIndex coN32 3))*y ^ 2=0:=by
   rw [hK2,map_mul] at e16
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) η (atIndex coV32 3)*e16 + η (atIndex coV32 4)*e8
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) η (atIndex coV32 4) ^ 2*hcomb +
   (η (atIndex coV32 3) ^ 3 + η (atIndex coV32 4) * η (atIndex coV32 2) ^ 2)*e32
 have hP2:wordsEval η wP2c1 y=0:=by
  have h1:=chk_c1_V4G η y;have h2':=chk_c1_V3G η y;have h3:=chk_c1_V4K η y;have h4:=chk_c1_P2 η y
  simp only [wordsEval_nil,wordsEval_sing,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1 h2' h3 h4
  rw [<- h4,<- h1,<- h2',<- h3,hG1sq];simp only [map_pow]
  have e16sq:z ^ 4 * η (atIndex coV32 3) ^ 4+wordsEval η wG1 y ^ 2*z ^ 2 * η (atIndex coV32 4) ^ 2 +
   wordsEval η wK2c1 y ^ 2=0:=by
   have hs:(z ^ 2 * η (atIndex coV32 3) ^ 2+wordsEval η wG1 y*z * η (atIndex coV32 4)+wordsEval η wK2c1 y) ^ 2=0:=by
    rw [e16,zero_pow (by decide)]
   rw [add_pow_char _ _ 2,add_pow_char _ _ 2] at hs
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hs
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) η (atIndex coV32 4) ^ 4*e16sq +
   (η (atIndex coV32 4) ^ 4*wordsEval η wG1 y ^ 2)*e32 +
   η (atIndex coV32 3) ^ 4*(z ^ 2 * η (atIndex coV32 4) ^ 2+wordsEval η wGTT5 y)*e32
 have hbez:=chk_c1_bez η y
 simp only [wordsEval_nil,wordsEval_one,hP1,hP2,mul_zero,add_zero] at hbez
 exact zero_ne_one hbez
theorem cert4_contra {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F)
 (α β κ a16 a8 a4 a2 a1:F) (hα : α ≠ 0)
 (h32:a16 ^ 2 +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 5)=0)
 (h16:a8 ^ 2+(α * (η hStar+(β / α) ^ 2 * η con32))*a16 +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 4) +
  β ^ 2 * η (atIndex coN32 4) + α ^ 2 * η ckEff * η (atIndex coR032 4)=0)
 (h8:a4 ^ 2+(α * (η hStar+(β / α) ^ 2 * η con32))*a8 +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 3) +
  β ^ 2 * η (atIndex coN32 3) + α ^ 2 * η ckEff * η (atIndex coR032 3)=0)
 (h4:a2 ^ 2+(α * (η hStar+(β / α) ^ 2 * η con32))*a4 +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 2) +
  β ^ 2 * η (atIndex coN32 2) + α ^ 2 * η ckEff * η (atIndex coR032 2)=0)
 (hw16:(η coh32 + α * (η hStar+(β / α) ^ 2 * η con32))*a16 +
  α ^ 2 * η ckEff * η (atIndex coR032 4)=κ * (η (atIndex coV32 4)+a16))
 (hw8 : η (atIndex coW32 3)+(η coh32 + α * (η hStar+(β / α) ^ 2 * η con32))*a8 +
  α ^ 2 * η ckEff * η (atIndex coR032 3)=κ * (η (atIndex coV32 3)+a8))
 (hw4 : η (atIndex coW32 2)+(η coh32 + α * (η hStar+(β / α) ^ 2 * η con32))*a4 +
  α ^ 2 * η ckEff * η (atIndex coR032 2)=κ * (η (atIndex coV32 2)+a4))
 (hw2:a1 ^ 2 + η coh32*a2 + η (atIndex coW32 1) +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 1) +
  β ^ 2 * η (atIndex coN32 1)=κ * (η (atIndex coV32 1)+a2))
 (hw1 : η coh32*a1 + η (atIndex coW32 0) +
  (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η com32+(β / α) ^ 3 * η con32)) *
   η (atIndex coT32 0) +
  β ^ 2 * η (atIndex coN32 0)=κ * (η (atIndex coV32 0)+a1)) :
 False:=by
 have hc:=bf64_consts;have hc4:=bf64_consts_c4
 set y:=β / α with hy
 let z:=α⁻¹
 have hβ : β=α * y:=(mul_div_cancel₀ β hα).symm
 have haz : α * z=1:=mul_inv_cancel₀ hα
 let u16:=a16*z;let u8:=a8*z;let u4:=a4*z;let u2:=a2*z
 have ha16:a16=α * u16:=by unfold u16;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) a16*haz
 have ha8:a8=α * u8:=by unfold u8;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) a8*haz
 have ha4:a4=α * u4:=by unfold u4;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) a4*haz
 have ha2:a2=α * u2:=by unfold u2;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) a2*haz
 have hGT:=wordsEval_wGT η y;have hG1:=wordsEval_wG1 η y
 have hGTT5:wordsEval η wGTT5 y=η (atIndex coT32 5)*wordsEval η wGT y:=by
  have h:=chk_c1_GTT5 η y;simp only [wordsEval_nil,wordsEval_sing,mul_zero,add_zero,<- hc.2.2.2.2.2.2.2.2.1] at h;exact h.symm
 have hG1sq:wordsEval η wG1sq y=wordsEval η wG1 y ^ 2:=by
  have h:=chk_c1_G1sq η y;simp only [wordsEval_nil,mul_zero,add_zero] at h;rw [<- h];ring
 have hG1_4:wordsEval η wG1_4 y=wordsEval η wG1 y ^ 4:=by
  have h:=chk_c4_G1_4 η y;simp only [wordsEval_nil,mul_zero,add_zero,hG1sq] at h;rw [<- h];ring
 have hG1_8:wordsEval η wG1_8 y=wordsEval η wG1 y ^ 8:=by
  have h:=chk_c4_G1_8 η y;simp only [wordsEval_nil,mul_zero,add_zero,hG1_4] at h;rw [<- h];ring
 have hG1_16:wordsEval η wG1_16 y=wordsEval η wG1 y ^ 16:=by
  have h:=chk_c4_G1_16 η y;simp only [wordsEval_nil,mul_zero,add_zero,hG1_8] at h;rw [<- h];ring
 have hK4:wordsEval η wK2c1 y=η (atIndex coT32 4)*wordsEval η wGT y + η ckEff * η (atIndex coR032 4) + η (atIndex coN32 4)*y ^ 2:=by
  have h:=chk_c1_K2 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_quad,hc.2.1,map_one,mul_one,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_mul] at h
  rw [<- h];ring
 have hK3:wordsEval η wK3 y=η (atIndex coT32 3)*wordsEval η wGT y + η ckEff * η (atIndex coR032 3) + η (atIndex coN32 3)*y ^ 2:=by
  have h:=chk_c4_K3 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_quad,hc.2.1,map_one,mul_one,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_mul] at h
  rw [<- h];ring
 have hK2:wordsEval η wK2_4 y=η (atIndex coT32 2)*wordsEval η wGT y + η ckEff * η (atIndex coR032 2) + η (atIndex coN32 2)*y ^ 2:=by
  have h:=chk_c4_K2_4 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_quad,hc.2.1,map_one,mul_one,mul_zero,add_zero,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.1,<- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_mul] at h
  rw [<- h];ring
 have hu16_2:u16 ^ 2=wordsEval η wGTT5 y:=by
  rw [hGTT5,hGT];unfold u16
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h32 +
   ((η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) * η (atIndex coT32 5))*(α * z+1)*haz
 have hu16_8:u16 ^ 8=wordsEval η ws16_8 y:=by
  have h4':=chk_c4_s16_4 η y;have h8':=chk_c4_s16_8 η y
  simp only [wordsEval_nil,mul_zero,add_zero] at h4' h8'
  rw [<- h8',<- h4',<- hu16_2];ring
 have hu8_2:u8 ^ 2=wordsEval η wG1 y*u16+wordsEval η wK2c1 y:=by
  rw [hK4,hGT,hG1];rw [hβ] at h16;unfold u8 u16
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h16 +
   (η (atIndex coT32 4)*(η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) +
    η ckEff * η (atIndex coR032 4) + η (atIndex coN32 4)*y ^ 2)*(α * z+1)*haz +
   (a16*z*(η hStar + η con32*y ^ 2))*haz
 have hu8_4:u8 ^ 4=wordsEval η ws8_4 y:=by
  have hs:=congrArg (· ^ 2) hu8_2
  rw [add_pow_char _ _ 2] at hs
  have h:=chk_c4_s8_4 η y;simp only [wordsEval_nil,mul_zero,add_zero,hG1sq] at h
  rw [<- h,<- hu16_2];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hs
 have hu8_8:u8 ^ 8=wordsEval η ws8_8 y:=by
  have h:=chk_c4_s8_8 η y;simp only [wordsEval_nil,mul_zero,add_zero] at h
  rw [<- h,<- hu8_4];ring
 have hu4_2:u4 ^ 2=wordsEval η wG1 y*u8+wordsEval η wK3 y:=by
  rw [hK3,hGT,hG1];rw [hβ] at h8;unfold u4 u8
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h8 +
   (η (atIndex coT32 3)*(η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) +
    η ckEff * η (atIndex coR032 3) + η (atIndex coN32 3)*y ^ 2)*(α * z+1)*haz +
   (a8*z*(η hStar + η con32*y ^ 2))*haz
 have hu4_8:u4 ^ 8=wordsEval η ws4_8 y:=by
  have hs:=congrArg (· ^ 4) hu4_2
  rw [show (4:ℕ)=2 ^ 2 by decide,add_pow_char_pow _ _ 2] at hs
  have hk2:=chk_c4_K3_2 η y;have hk4:=chk_c4_K3_4 η y;have hs4:=chk_c4_s4_8 η y
  simp only [wordsEval_nil,wordsEval_one,mul_one,mul_zero,add_zero] at hk2 hk4 hs4
  rw [<- hs4,hG1_4,<- hu8_4,<- hk4,<- hk2];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hs
 have hu2_2:u2 ^ 2=wordsEval η wG1 y*u4+wordsEval η wK2_4 y:=by
  rw [hK2,hGT,hG1];rw [hβ] at h4;unfold u2 u4
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) z ^ 2*h4 +
   (η (atIndex coT32 2)*(η c1Const + η hStar*y + η com32*y ^ 2 + η con32*y ^ 3) +
    η ckEff * η (atIndex coR032 2) + η (atIndex coN32 2)*y ^ 2)*(α * z+1)*haz +
   (a4*z*(η hStar + η con32*y ^ 2))*haz
 have hu2_16:u2 ^ 16=wordsEval η ws2_16 y:=by
  have hs:=congrArg (· ^ 8) hu2_2
  rw [show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2] at hs
  have hk2:=chk_c4_K2_2 η y;have hk4:=chk_c4_K2_4s η y;have hk8:=chk_c4_K2_8 η y;have hs2:=chk_c4_s2_16 η y
  simp only [wordsEval_nil,wordsEval_one,mul_one,mul_zero,add_zero] at hk2 hk4 hk8 hs2
  rw [<- hs2,hG1_8,<- hu4_8,<- hk8,<- hk4,<- hk2];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hs
 let Hg:=(η coh32 + α * wordsEval η wG1 y + κ) * α
 let K8:=κ ^ 8;let H8:=Hg ^ 8;let A8:=α ^ 16
 have eL1 : η (atIndex coV32 4 ^ 8)*K8+u16 ^ 8*H8 + η ((ckEff*atIndex coR032 4) ^ 8)*A8=0:=by
  have h0 : η (atIndex coV32 4) * κ + u16*Hg+(η ckEff * η (atIndex coR032 4)) * α ^ 2=0:=by
   dsimp only [Hg];rw [hG1];rw [ha16] at hw16;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hw16
  have h8':=congrArg (· ^ 8) h0
  rw [show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   zero_pow (by decide)] at h8'
  simp only [map_pow,map_mul,K8,H8,A8];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h8'
 have eL2 : η (atIndex coV32 3 ^ 8)*K8+u8 ^ 8*H8 + η ((ckEff*atIndex coR032 3) ^ 8)*A8=η (atIndex coW32 3 ^ 8):=by
  have h0 : η (atIndex coV32 3) * κ + u8*Hg+(η ckEff * η (atIndex coR032 3)) * α ^ 2=η (atIndex coW32 3):=by
   dsimp only [Hg];rw [hG1];rw [ha8] at hw8;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hw8
  have h8':=congrArg (· ^ 8) h0
  rw [show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2] at h8'
  simp only [map_pow,map_mul,K8,H8,A8];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h8'
 have eL3 : η (atIndex coV32 2 ^ 8)*K8+u4 ^ 8*H8 + η ((ckEff*atIndex coR032 2) ^ 8)*A8=η (atIndex coW32 2 ^ 8):=by
  have h0 : η (atIndex coV32 2) * κ + u4*Hg+(η ckEff * η (atIndex coR032 2)) * α ^ 2=η (atIndex coW32 2):=by
   dsimp only [Hg];rw [hG1];rw [ha4] at hw4;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hw4
  have h8':=congrArg (· ^ 8) h0
  rw [show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2] at h8'
  simp only [map_pow,map_mul,K8,H8,A8];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h8'
 rw [hc4.1,hc4.2.2.2.2.2.1,hu16_8] at eL1
 rw [hc4.2.1,hc4.2.2.2.2.2.2.1,hc4.2.2.2.2.2.2.2.2.1,hu8_8] at eL2
 rw [hc4.2.2.1,hc4.2.2.2.2.2.2.2.1,hc4.2.2.2.2.2.2.2.2.2.1,hu4_8] at eL3
 have hD8:=chk_c4_D8 η y;have hB8:=chk_c4_B8 η y;have hZ8:=chk_c4_Z8 η y
 simp only [wordsEval_sing] at hD8 hB8 hZ8
 have hD8e:wordsEval η wD8 y=
  η (elt 0xa826caf61d4c7c47)*wordsEval η ws16_8 y + η (elt 0x25ab474ecebe5694)*wordsEval η ws8_8 y +
  η (elt 0x9266172ec17394dc)*wordsEval η ws4_8 y:=hD8.symm
 have hB8e:wordsEval η wB8 y=
  η (elt 0x595174694217ec6d)*wordsEval η ws16_8 y + η (elt 0x3127d29c816015ac)*wordsEval η ws8_8 y +
  η (elt 0x217053dae11f568)*wordsEval η ws4_8 y:=hB8.symm
 have hZ8e:wordsEval η wZ8 y=
  η (elt 0xd47272db234a2f47)*wordsEval η ws16_8 y + η (elt 0xadbf2eb6617f34c7)*wordsEval η ws8_8 y +
  η (elt 0x23a69074e435db08)*wordsEval η ws4_8 y:=hZ8.symm
 rw [<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hD8e
 rw [<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hB8e
 rw [<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
  <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hZ8e
 simp only [map_add,map_mul] at hD8e hB8e hZ8e
 have hcrK:wordsEval η wD8 y*K8=wordsEval η wB8 y:=by
  rw [hD8e,hB8e]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   (η (elt 0x841baa67e30a0725)*wordsEval η ws4_8 y + η (elt 0x10236829ee7c12d5)*wordsEval η ws8_8 y)*eL1 +
   (η (elt 0xc0a4a1683376deb8)*wordsEval η ws4_8 y + η (elt 0x10236829ee7c12d5)*wordsEval η ws16_8 y)*eL2 +
   (η (elt 0xc0a4a1683376deb8)*wordsEval η ws8_8 y + η (elt 0x841baa67e30a0725)*wordsEval η ws16_8 y)*eL3
 have hcrA:wordsEval η wD8 y*A8=wordsEval η wZ8 y:=by
  rw [hD8e,hZ8e]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   (η (elt 0xc6cd8e3bfc6e6186)*wordsEval η ws4_8 y + η (elt 0xb1f9a8f41c1c47cc)*wordsEval η ws8_8 y)*eL1 +
   (η (elt 0x412259a0937cb9c3)*wordsEval η ws4_8 y + η (elt 0xb1f9a8f41c1c47cc)*wordsEval η ws16_8 y)*eL2 +
   (η (elt 0x412259a0937cb9c3)*wordsEval η ws8_8 y + η (elt 0xc6cd8e3bfc6e6186)*wordsEval η ws16_8 y)*eL3
 have hcrH:wordsEval η wD8 y*H8=η (elt 0x4e799525817a581d):=by
  rw [hD8e,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   <- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [map_add,map_mul]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   (η (elt 0x841baa67e30a0725) * η (elt 0xb1f9a8f41c1c47cc) + η (elt 0x10236829ee7c12d5) * η (elt 0xc6cd8e3bfc6e6186))*eL1 +
   (η (elt 0xc0a4a1683376deb8) * η (elt 0xb1f9a8f41c1c47cc) + η (elt 0x10236829ee7c12d5) * η (elt 0x412259a0937cb9c3))*eL2 +
   (η (elt 0xc0a4a1683376deb8) * η (elt 0xc6cd8e3bfc6e6186) + η (elt 0x841baa67e30a0725) * η (elt 0x412259a0937cb9c3))*eL3
 have hEq1:wordsEval η wEq1c4 y=0:=by
  have hHsq:H8 ^ 2=(η (coh32 ^ 16)+A8*wordsEval η wG1 y ^ 16+K8 ^ 2)*A8:=by
   have h1:H8 ^ 2=((η coh32 + α * wordsEval η wG1 y + κ) * α) ^ 16:=by dsimp only [H8,Hg];ring
   rw [mul_pow,show (16:ℕ)=2 ^ 4 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,show (2:ℕ) ^ 4=16 by decide] at h1
   simp only [map_pow,A8,K8]
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h1
  rw [hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hHsq
  have hd2:=chk_c4_D8_2 η y;have hb2:=chk_c4_B8_2 η y;have hzd:=chk_c4_ZD η y
  have hin:=chk_c4_Eq1in η y;have heq1:=chk_c4_Eq1 η y
  simp only [wordsEval_nil,wordsEval_sing,hc.2.1,map_one,mul_one,mul_zero,add_zero] at hd2 hb2 hzd hin heq1
  rw [<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,map_pow] at heq1
  rw [<- heq1,<- hin,<- hd2,<- hb2,<- hzd,hG1_16]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) (wordsEval η wD8 y ^ 3)*hHsq +
   (wordsEval η wD8 y*(wordsEval η wD8 y*H8 + η (elt 0x4e799525817a581d)))*hcrH +
   (wordsEval η wZ8 y*(wordsEval η wD8 y*K8+wordsEval η wB8 y))*hcrK +
   (wordsEval η wD8 y ^ 2 * η (elt 0x6383e347d025c1bf)+wordsEval η wD8 y*wordsEval η wG1 y ^ 16*(wordsEval η wD8 y*A8+wordsEval η wZ8 y) +
    wordsEval η wD8 y ^ 2*K8 ^ 2)*hcrA
 have hEq2:wordsEval η wEq2c4 y=0:=by
  have hgt2:=chk_c4_GT_2 η y;have hgt4:=chk_c4_GT_4 η y;have hgt8:=chk_c4_GT_8 η y
  have hmk0:=chk_c4_Mk8_0 η y;have hmk1:=chk_c4_Mk8_1 η y
  have hcn0:=chk_c4_Cn0 η y;have hcn1:=chk_c4_Cn1 η y;have hhn:=chk_c4_Hn η y
  have hcn016:=chk_c4_Cn0_16 η y;have hcn032:=chk_c4_Cn0_32 η y;have hcn116:=chk_c4_Cn1_16 η y
  have hhn16:=chk_c4_Hn_16 η y;have hhn32:=chk_c4_Hn_32 η y;have hhn48:=chk_c4_Hn_48 η y
  have ht2:=chk_c4_T2m η y;have ht3:=chk_c4_T3m η y;have hd2:=chk_c4_D8_2 η y;have hd3:=chk_c4_D8_3 η y
  have heq2:=chk_c4_Eq2 η y
  simp only [wordsEval_nil,wordsEval_sing,wordsEval_z16,hc.2.1,map_one,mul_one,mul_zero,add_zero] at hgt2 hgt4 hgt8 hmk0 hmk1 hcn0 hcn1 hhn hcn016 hcn032 hcn116 hhn16 hhn32 hhn48 ht2 ht3 hd2 hd3 heq2
  have hGT8:wordsEval η wGT_8 y=wordsEval η wGT y ^ 8:=by rw [<- hgt8,<- hgt4,<- hgt2];ring
  have hMk0e:wordsEval η wMk8_0 y=η (atIndex coT32 0) ^ 8*wordsEval η wGT y ^ 8 + η (atIndex coN32 0) ^ 8*y ^ 16:=by
   rw [<- hmk0,hGT8,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_pow,map_pow]
  have hMk1e:wordsEval η wMk8_1 y=η (atIndex coT32 1) ^ 8*wordsEval η wGT y ^ 8 + η (atIndex coN32 1) ^ 8*y ^ 16:=by
   rw [<- hmk1,hGT8,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.1,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_pow,map_pow]
  have hW1_8:(η coh32 ^ 8+K8)*a1 ^ 8=
   η (atIndex coW32 0) ^ 8+A8*wordsEval η wMk8_0 y+K8 * η (atIndex coV32 0) ^ 8:=by
   have h0:(η coh32 + κ)*a1=η (atIndex coW32 0) + α ^ 2*(η (atIndex coT32 0)*wordsEval η wGT y + η (atIndex coN32 0)*y ^ 2) + κ * η (atIndex coV32 0):=by
    rw [hGT];rw [hβ] at hw1;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hw1
   have h8':=congrArg (· ^ 8) h0
   rw [mul_pow,show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
    add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2] at h8'
   rw [hMk0e];dsimp only [K8,A8];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h8'
  have hW2_8:a1 ^ 16+(η coh32 ^ 8+K8)*a2 ^ 8=
   η (atIndex coW32 1) ^ 8+A8*wordsEval η wMk8_1 y+K8 * η (atIndex coV32 1) ^ 8:=by
   have h0:a1 ^ 2+(η coh32 + κ)*a2=η (atIndex coW32 1) + α ^ 2*(η (atIndex coT32 1)*wordsEval η wGT y + η (atIndex coN32 1)*y ^ 2) + κ * η (atIndex coV32 1):=by
    rw [hGT];rw [hβ] at hw2;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hw2
   have h8':=congrArg (· ^ 8) h0
   rw [show (8:ℕ)=2 ^ 3 by decide,add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,
    add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2] at h8'
   rw [hMk1e];dsimp only [K8,A8];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) h8'
  have hHn:wordsEval η wHn_8 y=wordsEval η wD8 y*(η coh32 ^ 8+K8):=by
   rw [<- hhn,<- hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,map_pow];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hcrK
  have hCn0:wordsEval η wCn0_8 y=wordsEval η wD8 y*(η (atIndex coW32 0) ^ 8+A8*wordsEval η wMk8_0 y+K8 * η (atIndex coV32 0) ^ 8):=by
   rw [<- hcn0,<- hc4.2.2.2.2.2.2.2.2.2.2.2.1,<- hc4.2.2.2.2.1,map_pow,map_pow]
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) wordsEval η wMk8_0 y*hcrA + η (atIndex coV32 0) ^ 8*hcrK
  have hCn1:wordsEval η wCn1_8 y=wordsEval η wD8 y*(η (atIndex coW32 1) ^ 8+A8*wordsEval η wMk8_1 y+K8 * η (atIndex coV32 1) ^ 8):=by
   rw [<- hcn1,<- hc4.2.2.2.2.2.2.2.2.2.2.1,<- hc4.2.2.2.1,map_pow,map_pow]
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) wordsEval η wMk8_1 y*hcrA + η (atIndex coV32 1) ^ 8*hcrK
  have hstep1:wordsEval η wHn_8 y*a1 ^ 8=wordsEval η wCn0_8 y:=by
   rw [hHn,hCn0];linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) wordsEval η wD8 y*hW1_8
  have hstep2:wordsEval η wD8 y*wordsEval η wCn0_8 y ^ 2+wordsEval η wHn_8 y ^ 3*a2 ^ 8=
   wordsEval η wHn_8 y ^ 2*wordsEval η wCn1_8 y:=by
   have hsq:=congrArg (· ^ 2) hstep1
   rw [mul_pow] at hsq
   linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) wordsEval η wD8 y*wordsEval η wHn_8 y ^ 2*hW2_8 +
    wordsEval η wD8 y*hsq+(wordsEval η wHn_8 y ^ 2*a2 ^ 8)*hHn +
    wordsEval η wHn_8 y ^ 2*hCn1
  have hstep3:wordsEval η wD8 y ^ 2*wordsEval η wCn0_8 y ^ 4+wordsEval η wHn_8 y ^ 6*a2 ^ 16=
   wordsEval η wHn_8 y ^ 4*wordsEval η wCn1_8 y ^ 2:=by
   have hsq:=congrArg (· ^ 2) hstep2
   rw [add_pow_char _ _ 2] at hsq;linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hsq
  have ha2_16:a2 ^ 16=A8*wordsEval η ws2_16 y:=by
   rw [ha2,mul_pow,hu2_16]
  rw [<- heq2,<- hcn032,<- hcn016,<- hd3,<- hd2,<- ht2,<- hhn32,<- hhn16,<- hcn116,<- ht3,<- hhn48,<- hhn32,<- hhn16]
  linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,show (4:F)=0 by rw [show (4:F)=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) wordsEval η wD8 y*hstep3 +
   (wordsEval η wHn_8 y ^ 6*wordsEval η wD8 y)*ha2_16 +
   (wordsEval η wHn_8 y ^ 6*wordsEval η ws2_16 y)*hcrA
 have hbez:=chk_c4_bez η y
 simp only [wordsEval_nil,wordsEval_one,hEq1,hEq2,mul_zero,add_zero] at hbez
 exact zero_ne_one hbez
theorem addPoly_of_coeffs {F:Type} [Field F] [CharP F 2] (A:F[X]) (hdeg:A.natDegree<=16)
 (h0 : ∀ k,k ≤ 16->k ≠ 0->k ≠ 1->k ≠ 2->k ≠ 4->k ≠ 8->k ≠ 16->A.coeff k=0) :
 ∃ A_add:F[X],AddPoly A_add/\A_add.natDegree ≤ 16/\A=C (A.coeff 0)+A_add:=by
 let A_add:F[X]:=C (A.coeff 1)*X+C (A.coeff 2)*X ^ 2+C (A.coeff 4)*X ^ 4 +
  C (A.coeff 8)*X ^ 8+C (A.coeff 16)*X ^ 16
 have hadd_p (c:F) (k:ℕ):AddPoly (C c*X ^ (2 ^ k)):=by
  intro R _ _ σ x y
  rcases subsingleton_or_nontrivial R with _ | _
  ·exact Subsingleton.elim _ _
  haveI:CharP R 2:=charP_of_injective_ringHom σ.injective 2
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,add_pow_char_pow _ _ 2,mul_add]
 have hadd:AddPoly A_add:=by
  intro R _ _ σ x y
  have h1:=hadd_p (A.coeff 1) 0 R σ x y
  have h2:=hadd_p (A.coeff 2) 1 R σ x y
  have h4:=hadd_p (A.coeff 4) 2 R σ x y
  have h8:=hadd_p (A.coeff 8) 3 R σ x y
  have h16:=hadd_p (A.coeff 16) 4 R σ x y
  simp only [pow_zero,pow_one,show (2:ℕ) ^ 2=4 by decide,show (2:ℕ) ^ 3=8 by decide,
   show (2:ℕ) ^ 4=16 by decide] at h1 h2 h4 h8 h16
  simp only [A_add,eval₂_add]
  linear_combination h1+h2+h4+h8+h16
 have hd:A_add.natDegree<=16:=by
  have t1:(C (A.coeff 1)*X).natDegree<=16:=(natDegree_C_mul_le _ _).trans (by simp)
  have t2:(C (A.coeff 2)*X ^ 2).natDegree<=16:=(natDegree_C_mul_le _ _).trans (by simp)
  have t4:(C (A.coeff 4)*X ^ 4).natDegree<=16:=(natDegree_C_mul_le _ _).trans (by simp)
  have t8:(C (A.coeff 8)*X ^ 8).natDegree<=16:=(natDegree_C_mul_le _ _).trans (by simp)
  have t16:(C (A.coeff 16)*X ^ 16).natDegree<=16:=(natDegree_C_mul_le _ _).trans (by simp)
  unfold A_add
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t4)) t8)) t16)
 refine ⟨A_add,hadd,hd,?_⟩
 ext k
 by_cases hgt:16 < k
 ·have hA:A.coeff k=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hAd:A_add.coeff k=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add,coeff_C,if_neg (by omega),zero_add,hA,hAd]
 ·simp only [A_add,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X]
  rcases (show k=0\/k=1\/k=2\/k=4\/k=8\/k=16\/
   (k<=16/\k ≠ 0/\k ≠ 1/\k ≠ 2/\k ≠ 4/\k ≠ 8/\k ≠ 16) by omega) with
   rfl | rfl | rfl | rfl | rfl | rfl | ⟨hk,h0',h1',h2',h4',h8',h16'⟩
  ·simp
  ·simp
  ·simp
  ·simp
  ·simp
  ·simp
  ·rw [h0 k hk h0' h1' h2' h4' h8' h16']
   simp [h0',h1',h2',h4',h8',h16',Ne.symm h1',Ne.symm h2',Ne.symm h4',Ne.symm h8',Ne.symm h16']
end BF64CertsS64
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
private theorem udn128.add {F:Type} [Field F] [CharP F 2] {a b:F[X]} (ha:udn128 a) (hb:udn128 b):udn128 (a+b):=by
 obtain ⟨x,rfl⟩:=ha;obtain ⟨y,rfl⟩:=hb
 exact ⟨x+y,by rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2]⟩
private theorem udn128.sub {F:Type} [Field F] [CharP F 2] {a b:F[X]} (ha:udn128 a) (hb:udn128 b):udn128 (a-b):=by
 rw [sub_eq_add_neg,CharTwo.neg_eq];exact ha.add hb
private theorem udn128.mul {F:Type} [Field F] [CharP F 2] {a b:F[X]} (ha:udn128 a) (hb:udn128 b):udn128 (a*b):=by
 obtain ⟨x,rfl⟩:=ha;obtain ⟨y,rfl⟩:=hb
 exact ⟨x*y,by rw [mul_pow]⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
namespace ProximityPrize.SubmissionBinaryLower.ucG.uvA
open Polynomial ucw uoI ujy
open ProximityPrize.SubmissionBinaryLower.ucG.umz
open scoped BigOperators Classical
local notation (priority := high) "X" => Polynomial.X
section Grid34_128_G5
variable {F : Type} [Field F] [CharP F 2]
private theorem udn128_one:udn128 (1:F[X]):=⟨1,by simp⟩
private theorem udn128_C [IsAlgClosed F] (a:F):udn128 (C a):=by
 obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq a (n:=128) (by decide)
 exact ⟨C z,by rw [<- map_pow,hz]⟩
private theorem udn128_sum {ι : Type} (s:Finset ι) (f : ι->F[X]) (hf : ∀ i ∈ s,udn128 (f i)) :
 udn128 (∑ i ∈ s,f i):=by
 induction s using Finset.cons_induction with
 | empty => exact ⟨0,by simp⟩
 | cons a s ha ih =>
  rw [Finset.sum_cons]
  exact (hf a (Finset.mem_cons_self a s)).add (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
private theorem uCOC_128_gen {ι : Type} [Fintype ι] (w P : ι->F[X])
 (pw : ∀ j,udn128 (w j)) (nn : ∀ j,P j ≠ 0)
 (sep:Function.Injective (fun j => (P j).natDegree % 128))
 (eq:(∑ j,w j*P j)=0) : ∀ j,w j=0:=by
 choose z hz using pw
 have eq' : (∑ j,(z j) ^ 128*P j)=0:=by
  convert eq using 2 with j;rw [<- hz j]
 have hz0:=umz.uCOC_128 z P nn sep eq'
 intro j;rw [hz j,hz0 j,zero_pow (by decide)]
private def A34 (E L T V W a b d1 g1:F[X]) (i:Fin 12):F[X]:=
 let P:=V+(a*L+b*T)*E
 let Q:=W+(d1*L+g1*T)*E ^ 2
 match i.val with
 | 0 => E ^ 2
 | 1 => L*E ^ 2
 | 2 => T*E ^ 2
 | 3 => L*T*E ^ 2
 | 4 => P*E
 | 5 => L*P*E
 | 6 => T*P*E
 | 7 => L*T*P*E
 | 8 => Q
 | 9 => L*Q
 | 10 => T*Q
 | 11 => L*T*Q
 | _ => 0
private def B34 (E L T N V W a b d1 g1:F[X]) (i:Fin 12):F[X]:=
 match i.val with
 | 0 => E ^ 2
 | 1 => E ^ 2*L
 | 2 => E ^ 2*T
 | 3 => E ^ 2*L*T
 | 4 => E*V
 | 5 => E*L*V
 | 6 => E*T*V+E ^ 2*N*b
 | 7 => E*L*T*V+(E ^ 2*L*N*b+E ^ 2*N*a)
 | 8 => W
 | 9 => L*W
 | 10 => T*W+E ^ 2*N*g1
 | 11 => L*T*W+(E ^ 2*L*N*g1+E ^ 2*N*d1)
 | _ => 0
private def M34 (a b d1 g1 j k m n:F[X]) (i c:Fin 12):F[X]:=
 match i.val,c.val with
 | 0,0 => 1
 | 1,1 => 1
 | 2,2 => 1
 | 3,3 => 1
 | 4,1 => a
 | 4,2 => b
 | 4,4 => 1
 | 5,0 => a*k
 | 5,1 => a*j
 | 5,2 => a
 | 5,3 => b
 | 5,5 => 1
 | 6,1 => b*n
 | 6,2 => b*m
 | 6,3 => a
 | 6,6 => 1
 | 7,0 => b*k*n
 | 7,1 => a*n+b*j*n
 | 7,2 => a*k+a*m+b*n
 | 7,3 => a*j+b*m
 | 7,7 => 1
 | 8,1 => d1
 | 8,2 => g1
 | 8,8 => 1
 | 9,0 => d1*k
 | 9,1 => d1*j
 | 9,2 => d1
 | 9,3 => g1
 | 9,9 => 1
 | 10,1 => g1*n
 | 10,2 => g1*m
 | 10,3 => d1
 | 10,10 => 1
 | 11,0 => g1*k*n
 | 11,1 => d1*n+g1*j*n
 | 11,2 => d1*k+d1*m+g1*n
 | 11,3 => d1*j+g1*m
 | 11,11 => 1
 | _,_ => 0
private theorem M34_diag (a b d1 g1 j k m n:F[X]) (i:Fin 12) :
 M34 a b d1 g1 j k m n i i=1:=by
 rcases i with ⟨iv,hiv⟩
 match iv,hiv with
 | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ | 10,_ | 11,_ => rfl
 | _+12,h => exact absurd h (by omega)
private theorem M34_upper (a b d1 g1 j k m n:F[X]) (i c:Fin 12) (h:i.val < c.val) :
 M34 a b d1 g1 j k m n i c=0:=by
 unfold M34;split <;> first | rfl | omega
private theorem M34_udn_0 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨0,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact udn128_one
 | 1,_ => exact ⟨0,by simp [M34]⟩
 | 2,_ => exact ⟨0,by simp [M34]⟩
 | 3,_ => exact ⟨0,by simp [M34]⟩
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_1 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨1,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact udn128_one
 | 2,_ => exact ⟨0,by simp [M34]⟩
 | 3,_ => exact ⟨0,by simp [M34]⟩
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_2 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨2,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact ⟨0,by simp [M34]⟩
 | 2,_ => exact udn128_one
 | 3,_ => exact ⟨0,by simp [M34]⟩
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_3 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨3,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact ⟨0,by simp [M34]⟩
 | 2,_ => exact ⟨0,by simp [M34]⟩
 | 3,_ => exact udn128_one
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_4 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨4,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact pa
 | 2,_ => exact pb
 | 3,_ => exact ⟨0,by simp [M34]⟩
 | 4,_ => exact udn128_one
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_5 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨5,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pa.mul pk)
 | 1,_ => exact (pa.mul pj)
 | 2,_ => exact pa
 | 3,_ => exact pb
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact udn128_one
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_6 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨6,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact (pb.mul pn)
 | 2,_ => exact (pb.mul pm)
 | 3,_ => exact pa
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact udn128_one
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_7 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨7,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((pb.mul pk).mul pn)
 | 1,_ => exact ((pa.mul pn).add ((pb.mul pj).mul pn))
 | 2,_ => exact (((pa.mul pk).add (pa.mul pm)).add (pb.mul pn))
 | 3,_ => exact ((pa.mul pj).add (pb.mul pm))
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact udn128_one
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_8 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨8,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact pd1
 | 2,_ => exact pg1
 | 3,_ => exact ⟨0,by simp [M34]⟩
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact udn128_one
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_9 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨9,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pd1.mul pk)
 | 1,_ => exact (pd1.mul pj)
 | 2,_ => exact pd1
 | 3,_ => exact pg1
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact udn128_one
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_10 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨10,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M34]⟩
 | 1,_ => exact (pg1.mul pn)
 | 2,_ => exact (pg1.mul pm)
 | 3,_ => exact pd1
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact udn128_one
 | 11,_ => exact ⟨0,by simp [M34]⟩
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn_11 {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (c:Fin 12):udn128 (M34 a b d1 g1 j k m n ⟨11,by decide⟩ c):=by
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((pg1.mul pk).mul pn)
 | 1,_ => exact ((pd1.mul pn).add ((pg1.mul pj).mul pn))
 | 2,_ => exact (((pd1.mul pk).add (pd1.mul pm)).add (pg1.mul pn))
 | 3,_ => exact ((pd1.mul pj).add (pg1.mul pm))
 | 4,_ => exact ⟨0,by simp [M34]⟩
 | 5,_ => exact ⟨0,by simp [M34]⟩
 | 6,_ => exact ⟨0,by simp [M34]⟩
 | 7,_ => exact ⟨0,by simp [M34]⟩
 | 8,_ => exact ⟨0,by simp [M34]⟩
 | 9,_ => exact ⟨0,by simp [M34]⟩
 | 10,_ => exact ⟨0,by simp [M34]⟩
 | 11,_ => exact udn128_one
 | _+12,h => exact absurd h (by omega)
private theorem M34_udn {a b d1 g1 j k m n:F[X]}
 (pa:udn128 a) (pb:udn128 b) (pd1:udn128 d1) (pg1:udn128 g1)
 (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (r c:Fin 12):udn128 (M34 a b d1 g1 j k m n r c):=by
 rcases r with ⟨rv,hrv⟩
 match rv,hrv with
 | 0,_ => exact M34_udn_0 pa pb pd1 pg1 pj pk pm pn c
 | 1,_ => exact M34_udn_1 pa pb pd1 pg1 pj pk pm pn c
 | 2,_ => exact M34_udn_2 pa pb pd1 pg1 pj pk pm pn c
 | 3,_ => exact M34_udn_3 pa pb pd1 pg1 pj pk pm pn c
 | 4,_ => exact M34_udn_4 pa pb pd1 pg1 pj pk pm pn c
 | 5,_ => exact M34_udn_5 pa pb pd1 pg1 pj pk pm pn c
 | 6,_ => exact M34_udn_6 pa pb pd1 pg1 pj pk pm pn c
 | 7,_ => exact M34_udn_7 pa pb pd1 pg1 pj pk pm pn c
 | 8,_ => exact M34_udn_8 pa pb pd1 pg1 pj pk pm pn c
 | 9,_ => exact M34_udn_9 pa pb pd1 pg1 pj pk pm pn c
 | 10,_ => exact M34_udn_10 pa pb pd1 pg1 pj pk pm pn c
 | 11,_ => exact M34_udn_11 pa pb pd1 pg1 pj pk pm pn c
 | _+12,h => exact absurd h (by omega)
private theorem g34_row_0 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨0,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨0,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
private theorem g34_row_1 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨1,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨1,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g34_row_2 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨2,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨2,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g34_row_3 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨3,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨3,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g34_row_4 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨4,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨4,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g34_row_5 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨5,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨5,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*a)*ll
private theorem g34_row_6 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨6,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨6,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*b)*tt
private theorem g34_row_7 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨7,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨7,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*T*a+E ^ 2*b*n)*ll+(E ^ 2*L*b+E ^ 2*a)*tt
private theorem g34_row_8 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨8,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨8,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g34_row_9 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨9,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨9,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*d1)*ll
private theorem g34_row_10 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨10,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨10,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*g1)*tt
private theorem g34_row_11 {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) :
 A34 E L T V W a b d1 g1 ⟨11,by decide⟩=∑ col:Fin 12,M34 a b d1 g1 j k m n ⟨11,by decide⟩ col*B34 E L T N V W a b d1 g1 col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A34,M34,B34,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 2*T*d1+E ^ 2*g1*n)*ll+(E ^ 2*L*g1+E ^ 2*d1)*tt
private theorem g34_row {E L T N V W a b d1 g1 j k m n:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L) (r:Fin 12) :
 A34 E L T V W a b d1 g1 r=∑ col:Fin 12,M34 a b d1 g1 j k m n r col*B34 E L T N V W a b d1 g1 col:=by
 rcases r with ⟨rv,hrv⟩
 match rv,hrv with
 | 0,_ => exact g34_row_0 ll tt
 | 1,_ => exact g34_row_1 ll tt
 | 2,_ => exact g34_row_2 ll tt
 | 3,_ => exact g34_row_3 ll tt
 | 4,_ => exact g34_row_4 ll tt
 | 5,_ => exact g34_row_5 ll tt
 | 6,_ => exact g34_row_6 ll tt
 | 7,_ => exact g34_row_7 ll tt
 | 8,_ => exact g34_row_8 ll tt
 | 9,_ => exact g34_row_9 ll tt
 | 10,_ => exact g34_row_10 ll tt
 | 11,_ => exact g34_row_11 ll tt
 | _+12,h => exact absurd h (by omega)
theorem grid34_128 [IsAlgClosed F] {E L T N V W R a b c d g h u j k m n:F[X]}
 (en:E ≠ 0) (dl:L.natDegree=64) (dt:T.natDegree=32) (dn:N.natDegree<=16)
 (vn:V ≠ 0) (wn:W ≠ 0)
 (hV_lo:E.natDegree < V.natDegree) (hW_lo:2*E.natDegree < W.natDegree+16)
 (hsep1:(2*E.natDegree) % 32 ≠ (E.natDegree+V.natDegree) % 32)
 (hsep2:(2*E.natDegree) % 32 ≠ W.natDegree % 32)
 (hsep3:(E.natDegree+V.natDegree) % 32 ≠ W.natDegree % 32)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0) (dm:m.natDegree=0) (dn0:n.natDegree=0)
 (pa:udn128 a) (pb:udn128 b) (pc:udn128 c) (pd:udn128 d) (pg:udn128 g)
 (ph:udn128 h) (pu:udn128 u) (pj:udn128 j) (pk:udn128 k) (pm:udn128 m) (pn:udn128 n)
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2) :
 Independent34_128 E R L:=by
 let d1:=d-h*a
 let g1:=g-h*b
 have dd1:d1.natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
 have dg1:g1.natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
 have pd1:udn128 d1:=pd.sub (ph.mul pa)
 have pg1:udn128 g1:=pg.sub (ph.mul pb)
 let P:=V+(a*L+b*T)*E
 let Q:=W+(d1*L+g1*T)*E ^ 2
 have hP:R=P+c*E:=by dsimp only [P];rw [rv];ring
 have hQ:R ^ 2=Q+h*P*E+u*E ^ 2:=by dsimp only [Q,P,d1,g1];rw [rw0];ring
 intro a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ rel
 let w:Fin 3->Fin 4->F[X]:=fun i s => match i.val,s.val with
  | 0,0 => a₀ | 1,0 => b₀ | 2,0 => c₀
  | 0,1 => a₁ | 1,1 => b₁ | 2,1 => c₁
  | 0,2 => a₂ | 1,2 => b₂ | 2,2 => c₂
  | 0,3 => a₃ | 1,3 => b₃ | 2,3 => c₃
  | _,_ => 0
 let r0 (s:Fin 4):=(w 0 s) ^ 128+c*(w 1 s) ^ 128+u*(w 2 s) ^ 128
 let r1 (s:Fin 4):=(w 1 s) ^ 128+h*(w 2 s) ^ 128
 let r2 (s:Fin 4):=(w 2 s) ^ 128
 have hr_eq : ∀ s:Fin 4,
  (w 0 s) ^ 128*E ^ 2+(w 1 s) ^ 128*R*E+(w 2 s) ^ 128*R ^ 2=
  r0 s*E ^ 2+r1 s*(P*E)+r2 s*Q:=by
  intro s;dsimp only [r0,r1,r2]
  linear_combination (w 1 s) ^ 128*E*hP+(w 2 s) ^ 128*hQ
 have hL3:L ^ 3=L*T+j*T+(j ^ 2+k)*L+j*k:=by
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  linear_combination (L+j)*ll
 have hL_conv : ∀ (s:Fin 4->F[X]),
  s 0+s 1*L+s 2*L ^ 2+s 3*L ^ 3=
  (s 0+k*s 2+j*k*s 3)+(s 1+j*s 2+(j ^ 2+k)*s 3)*L +
   (s 2+j*s 3)*T+s 3*(L*T):=by
  intro s;linear_combination s 2*ll+s 3*hL3
 let xs:Fin 12->F[X]:=fun idx => match idx.val with
  | 0 => r0 0+k*r0 2+j*k*r0 3 | 1 => r0 1+j*r0 2+(j ^ 2+k)*r0 3
  | 2 => r0 2+j*r0 3 | 3 => r0 3
  | 4 => r1 0+k*r1 2+j*k*r1 3 | 5 => r1 1+j*r1 2+(j ^ 2+k)*r1 3
  | 6 => r1 2+j*r1 3 | 7 => r1 3
  | 8 => r2 0+k*r2 2+j*k*r2 3 | 9 => r2 1+j*r2 2+(j ^ 2+k)*r2 3
  | 10 => r2 2+j*r2 3 | 11 => r2 3
  | _ => 0
 have hrel:(∑ idx:Fin 12,xs idx*A34 E L T V W a b d1 g1 idx)=0:=by
  have h0:=hr_eq 0;have h1:=hr_eq 1;have h2':=hr_eq 2;have h3:=hr_eq 3
  have hsum_j :
   (r0 0+r0 1*L+r0 2*L ^ 2+r0 3*L ^ 3)*E ^ 2 +
   (r1 0+r1 1*L+r1 2*L ^ 2+r1 3*L ^ 3)*(P*E) +
   (r2 0+r2 1*L+r2 2*L ^ 2+r2 3*L ^ 3)*Q=0:=by
   dsimp only [w] at h0 h1 h2' h3
   clear_value P Q d1 g1 r0 r1 r2
   linear_combination rel-h0-L*h1-L ^ 2*h2' - L ^ 3*h3
  rw [hL_conv r0,hL_conv r1,hL_conv r2] at hsum_j
  have hA : ∀ idx:Fin 12,A34 E L T V W a b d1 g1 idx=
   match idx.val with
   | 0 => E ^ 2 | 1 => L*E ^ 2 | 2 => T*E ^ 2 | 3 => L*T*E ^ 2
   | 4 => P*E | 5 => L*P*E | 6 => T*P*E | 7 => L*T*P*E
   | 8 => Q | 9 => L*Q | 10 => T*Q | 11 => L*T*Q | _ => 0:=fun _ => rfl
  simp_rw [hA]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,add_zero,xs]
  clear_value P Q d1 g1 r0 r1 r2
  linear_combination hsum_j
 have pw (z:F[X]):udn128 (z ^ 128):=⟨z,rfl⟩
 have pj2:udn128 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pr0 (s:Fin 4):udn128 (r0 s):=((pw _).add (pc.mul (pw _))).add (pu.mul (pw _))
 have pr1 (s:Fin 4):udn128 (r1 s):=(pw _).add (ph.mul (pw _))
 have pr2 (s:Fin 4):udn128 (r2 s):=pw _
 have pxs : ∀ idx:Fin 12,udn128 (xs idx):=by
  rintro ⟨iv,hiv⟩
  match iv,hiv with
  | 0,_ => exact ((pr0 0).add (pk.mul (pr0 2))).add ((pj.mul pk).mul (pr0 3))
  | 1,_ => exact ((pr0 1).add (pj.mul (pr0 2))).add ((pj2.add pk).mul (pr0 3))
  | 2,_ => exact (pr0 2).add (pj.mul (pr0 3))
  | 3,_ => exact pr0 3
  | 4,_ => exact ((pr1 0).add (pk.mul (pr1 2))).add ((pj.mul pk).mul (pr1 3))
  | 5,_ => exact ((pr1 1).add (pj.mul (pr1 2))).add ((pj2.add pk).mul (pr1 3))
  | 6,_ => exact (pr1 2).add (pj.mul (pr1 3))
  | 7,_ => exact pr1 3
  | 8,_ => exact ((pr2 0).add (pk.mul (pr2 2))).add ((pj.mul pk).mul (pr2 3))
  | 9,_ => exact ((pr2 1).add (pj.mul (pr2 2))).add ((pj2.add pk).mul (pr2 3))
  | 10,_ => exact (pr2 2).add (pj.mul (pr2 3))
  | 11,_ => exact pr2 3
  | _+12,h => exact absurd h (by omega)
 let B:=B34 E L T N V W a b d1 g1
 let M:=M34 a b d1 g1 j k m n
 let yvec:Fin 12->F[X]:=fun col => ∑ r:Fin 12,M r col*xs r
 have hrel2:(∑ col:Fin 12,yvec col*B col)=0:=by
  have h1:(∑ r:Fin 12,xs r * ∑ col:Fin 12,M r col*B col)=0:=by
   simpa only [g34_row ll tt] using hrel
  rw [<- h1]
  simp_rw [yvec,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro col _
  apply Finset.sum_congr rfl;intro r _
  ring
 have pY : ∀ col:Fin 12,udn128 (yvec col):=fun col =>
  udn128_sum Finset.univ _ (fun r _ => (M34_udn pa pb pd1 pg1 pj pk pm pn r col).mul (pxs r))
 have ln:L ≠ 0:=by intro z;rw [z,natDegree_zero] at dl;omega
 have tn:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have ml {{p q:F[X]}} {{x y:ℕ}} (hp:p.natDegree<=x) (hq:q.natDegree<=y) :
  (p*q).natDegree<=x+y:=natDegree_mul_le.trans (Nat.add_le_add hp hq)
 have al {{p q:F[X]}} {{x:ℕ}} (hp:p.natDegree<=x) (hq:q.natDegree<=x) :
  (p+q).natDegree<=x:=(natDegree_add_le _ _).trans (max_le hp hq)
 have meq {{p q:F[X]}} {{x y:ℕ}} (hp:p ≠ 0) (hq:q ≠ 0) (dp:p.natDegree=x) (dq:q.natDegree=y) :
  (p*q).natDegree=x+y:=by rw [natDegree_mul hp hq,dp,dq]
 let baseD:Fin 12->ℕ:=fun idx => match idx.val with
  | 0 | 1 | 2 | 3 => 2*E.natDegree
  | 4 | 5 | 6 | 7 => E.natDegree+V.natDegree
  | _ => W.natDegree
 let offD:Fin 12->ℕ:=fun idx => match idx.val with
  | 0 | 4 | 8 => 0 | 1 | 5 | 9 => 64 | 2 | 6 | 10 => 32 | _ => 96
 have dB : ∀ idx:Fin 12,(B idx).natDegree=baseD idx+offD idx:=by
  intro idx;fin_cases idx <;> simp only [B,B34,baseD,offD]
  ·rw [natDegree_pow];omega
  ·have:=meq (pow_ne_zero 2 en) ln (by rw [natDegree_pow]) dl;omega
  ·have:=meq (pow_ne_zero 2 en) tn (by rw [natDegree_pow]) dt;omega
  ·have:=meq (mul_ne_zero (pow_ne_zero 2 en) ln) tn (meq (pow_ne_zero 2 en) ln (by rw [natDegree_pow]) dl) dt;omega
  ·have:=meq en vn rfl rfl;omega
  ·have:=meq (mul_ne_zero en ln) vn (meq en ln rfl dl) rfl;omega
  ·have hl:(E*T*V).natDegree=E.natDegree+V.natDegree+32:=by have:=meq (mul_ne_zero en tn) vn (meq en tn rfl dt) rfl;omega
   have ht:(E ^ 2*N*b).natDegree<=2*E.natDegree+16:=(ml (ml (by rw [natDegree_pow]) dn) db.le).trans (by omega)
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  ·have hl:(E*L*T*V).natDegree=E.natDegree+V.natDegree+96:=by have:=meq (mul_ne_zero (mul_ne_zero en ln) tn) vn (meq (mul_ne_zero en ln) tn (meq en ln rfl dl) dt) rfl;omega
   have ht1:(E ^ 2*L*N*b).natDegree<=2*E.natDegree+80:=(ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) db.le).trans (by omega)
   have ht2:(E ^ 2*N*a).natDegree<=2*E.natDegree+80:=(ml (ml (by rw [natDegree_pow]) dn) da.le).trans (by omega)
   have ht:=al ht1 ht2
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  ·omega
  ·have:=meq ln wn dl rfl;omega
  ·have hl:(T*W).natDegree=W.natDegree+32:=by have:=meq tn wn dt rfl;omega
   have ht:(E ^ 2*N*g1).natDegree<=2*E.natDegree+16:=(ml (ml (by rw [natDegree_pow]) dn) dg1.le).trans (by omega)
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  ·have hl:(L*T*W).natDegree=W.natDegree+96:=by have:=meq (mul_ne_zero ln tn) wn (meq ln tn dl dt) rfl;omega
   have ht1:(E ^ 2*L*N*g1).natDegree<=2*E.natDegree+80:=(ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) dg1.le).trans (by omega)
   have ht2:(E ^ 2*N*d1).natDegree<=2*E.natDegree+80:=(ml (ml (by rw [natDegree_pow]) dn) dd1.le).trans (by omega)
   have ht:=al ht1 ht2
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
 have hY0 : ∀ col:Fin 12,yvec col=0:=by
  apply uCOC_128_gen yvec B pY
  ·intro idx;fin_cases idx
   ·exact pow_ne_zero 2 en
   ·intro hz;dsimp only at hz;have hd:=dB ⟨1,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨2,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨3,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨4,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨5,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨6,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨7,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·exact wn
   ·intro hz;dsimp only at hz;have hd:=dB ⟨9,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨10,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
   ·intro hz;dsimp only at hz;have hd:=dB ⟨11,by decide⟩;rw [hz,natDegree_zero] at hd;simp [baseD,offD] at hd;try omega
  ·intro i1 i2 hij
   dsimp only at hij;rw [dB i1,dB i2] at hij
   have hoff32 : ∀ idx:Fin 12,offD idx % 32=0:=by intro idx;fin_cases idx <;> decide
   have hofflt : ∀ idx:Fin 12,offD idx < 128:=by intro idx;fin_cases idx <;> decide
   have h32:baseD i1 % 32=baseD i2 % 32:=by
    have h1:=hoff32 i1;have h2':=hoff32 i2
    have:=congrArg (· % 32) hij;omega
   have hbase_div : ∀ i:Fin 12,baseD i=match i.val / 4 with | 0 => 2*E.natDegree | 1 => E.natDegree+V.natDegree | _ => W.natDegree:=by
    intro i;fin_cases i <;> rfl
   have hoff_mod : ∀ i:Fin 12,offD i=match i.val % 4 with | 0 => 0 | 1 => 64 | 2 => 32 | _ => 96:=by
    intro i;fin_cases i <;> rfl
   have hrow:i1.val / 4=i2.val / 4:=by
    rw [hbase_div,hbase_div] at h32
    have a1:i1.val / 4 < 3:=by omega
    have a2:i2.val / 4 < 3:=by omega
    rcases (show i1.val / 4=0\/i1.val / 4=1\/i1.val / 4=2 by omega) with r1 | r1 | r1 <;>
    rcases (show i2.val / 4=0\/i2.val / 4=1\/i2.val / 4=2 by omega) with r2 | r2 | r2 <;>
    simp only [r1,r2] at h32 ⊢ <;>
     first | rfl | exact absurd h32 hsep1 | exact absurd h32 hsep2 | exact absurd h32 hsep3 |
      exact absurd h32.symm hsep1 | exact absurd h32.symm hsep2 | exact absurd h32.symm hsep3
   have hbeq:baseD i1=baseD i2:=by rw [hbase_div,hbase_div,hrow]
   rw [hbeq] at hij
   have hoff:offD i1=offD i2:=by have o1:=hofflt i1;have o2:=hofflt i2;omega
   have hcol:i1.val % 4=i2.val % 4:=by
    rw [hoff_mod,hoff_mod] at hoff
    rcases (show i1.val % 4=0\/i1.val % 4=1\/i1.val % 4=2\/i1.val % 4=3 by omega) with c1 | c1 | c1 | c1 <;>
    rcases (show i2.val % 4=0\/i2.val % 4=1\/i2.val % 4=2\/i2.val % 4=3 by omega) with c2 | c2 | c2 | c2 <;>
    simp only [c1,c2] at hoff ⊢ <;> first | rfl | omega
   exact Fin.ext (by omega)
  ·exact hrel2
 have back : ∀ d:ℕ,d ≤ 11->∀ r:Fin 12,r.val=11-d->xs r=0:=by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
   intro hd r hr
   have h0:=hY0 r;dsimp only [yvec] at h0
   have hsum:(∑ s:Fin 12,M s r*xs s)=xs r:=by
    rw [Finset.sum_eq_single r]
    ·dsimp only [M];rw [M34_diag,one_mul]
    ·intro s _ hsr
     by_cases hlt:s.val < r.val
     ·dsimp only [M];rw [M34_upper a b d1 g1 j k m n s r hlt,zero_mul]
     ·have hgt:r.val < s.val:=by by_contra! hle;exact hsr (Fin.ext (by omega))
      have hxs:xs s=0:=ih (11-s.val) (by omega) (by omega) s (by omega)
      rw [hxs,mul_zero]
    ·intro h;exact absurd (Finset.mem_univ r) h
   rw [hsum] at h0;exact h0
 have hz : ∀ r:Fin 12,xs r=0:=fun r => back (11-r.val) (by omega) r (by omega)
 have un_L : ∀ s:Fin 4->F[X],
  s 0+k*s 2+j*k*s 3=0->s 1+j*s 2+(j ^ 2+k)*s 3=0->
  s 2+j*s 3=0->s 3=0->∀ q:Fin 4,s q=0:=by
  intro s h0 h1 h2' h3 q
  simp only [h3,mul_zero,add_zero] at h2'
  simp only [h3,h2',mul_zero,add_zero] at h1 h0
  fin_cases q <;> assumption
 have hr2 : ∀ q,r2 q=0:=un_L r2 (hz 8) (hz 9) (hz 10) (hz 11)
 have hr1 : ∀ q,r1 q=0:=un_L r1 (hz 4) (hz 5) (hz 6) (hz 7)
 have hr0 : ∀ q,r0 q=0:=un_L r0 (hz 0) (hz 1) (hz 2) (hz 3)
 have hw2 (q:Fin 4):w 2 q=0:=eq_zero_of_pow_eq_zero (hr2 q)
 have hw1 (q:Fin 4):w 1 q=0:=by
  have h:=hr1 q;simp only [r1,hw2 q,zero_pow (by decide:(128:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 have hw0 (q:Fin 4):w 0 q=0:=by
  have h:=hr0 q;simp only [r0,hw2 q,hw1 q,zero_pow (by decide:(128:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 exact ⟨hw0 0,hw1 0,hw2 0,hw0 1,hw1 1,hw2 1,hw0 2,hw1 2,hw2 2,hw0 3,hw1 3,hw2 3⟩
theorem indep34_128_shift [IsAlgClosed F] {e r1 L:F[X]} (α : F)
 (ind:Independent34_128 e r1 L) :
 Independent34_128 e (r1+C α * Polynomial.X ^ 128*e) L:=by
 obtain ⟨β,hβ⟩:=IsAlgClosed.exists_pow_nat_eq α (n:=128) (by decide)
 let t:F[X]:=C β * Polynomial.X
 have ht:t ^ 128=C α * Polynomial.X ^ 128:=by unfold t;rw [mul_pow,<- map_pow,hβ]
 intro a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ rel
 have h128 (u v w:F[X]):(u+v*t+w*t ^ 2) ^ 128=u ^ 128+v ^ 128*t ^ 128+w ^ 128*(t ^ 128) ^ 2:=by
  have hp2:(t ^ 2) ^ 128=(t ^ 128) ^ 2:=by rw [<- pow_mul,mul_comm,pow_mul]
  rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   show (2:ℕ) ^ 7=128 by decide,mul_pow v t,mul_pow w (t ^ 2),hp2]
 have h2:(r1+C α * Polynomial.X ^ 128*e) ^ 2=r1 ^ 2+(C α * Polynomial.X ^ 128) ^ 2*e ^ 2:=by
  rw [add_pow_char _ _ 2,mul_pow]
 have rel' :
  (a₀ + b₀ * t+c₀ * t ^ 2) ^ 128*e ^ 2+b₀ ^ 128*r1*e+c₀ ^ 128*r1 ^ 2 +
  (a₁ + b₁ * t+c₁ * t ^ 2) ^ 128*L*e ^ 2+b₁ ^ 128*L*r1*e+c₁ ^ 128*L*r1 ^ 2 +
  (a₂ + b₂ * t+c₂ * t ^ 2) ^ 128*L ^ 2*e ^ 2+b₂ ^ 128*L ^ 2*r1*e+c₂ ^ 128*L ^ 2*r1 ^ 2 +
  (a₃ + b₃ * t+c₃ * t ^ 2) ^ 128*L ^ 3*e ^ 2+b₃ ^ 128*L ^ 3*r1*e+c₃ ^ 128*L ^ 3*r1 ^ 2=0:=by
  rw [h128,h128,h128,h128,ht]
  rw [h2] at rel;linear_combination rel
 obtain ⟨h0,rfl,rfl,h1,rfl,rfl,h2',rfl,rfl,h3,rfl,rfl⟩:=ind _ _ _ _ _ _ _ _ _ _ _ _ rel'
 simp only [zero_mul,add_zero] at h0 h1 h2' h3
 exact ⟨h0,rfl,rfl,h1,rfl,rfl,h2',rfl,rfl,h3,rfl,rfl⟩
private theorem rowTop32_g5:coc32=plus (plus (plus coR032 (scale cor032 low5)) (scale cor132 coT32)) (shift 7 [1]):=by
 decide +kernel
private theorem rowR232_g5:sq coc32=plus (plus (plus (plus coWR32 (scale corh32 coV32)) (scale cord32 low5)) (scale corg32 coT32)) (shift 7 coru32):=by
 decide +kernel
private theorem Vv3_nz_g5:atIndex coV32 3*atIndex coR032 4+atIndex coV32 4*atIndex coR032 3 ≠ 0:=by
 decide +kernel
private theorem W0_c16_nz_g5:corh32*(atIndex coV32 4) ^ 2+coh32*(atIndex coR032 4) ^ 2 ≠ 0:=by
 decide +kernel
private theorem coR0_c4_nz_g5:atIndex coR032 4 ≠ 0:=by decide +kernel
private theorem coV0_c4_nz_g5:atIndex coV32 4 ≠ 0:=by decide +kernel
private theorem nd_ne_zero {p:F[X]} {n:ℕ} (h:p.natDegree=n) (hn:0 < n):p ≠ 0:=by
 intro hz;rw [hz,natDegree_zero] at h;omega
private theorem not_pow2_9_15 {k:ℕ} (h1:9<=k) (h2:k<=15) (j:ℕ):k ≠ 2 ^ j:=by
 rcases (show j<=3\/4<=j by omega) with hj | hj
 ·have:2 ^ j<=8:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
 ·have:16<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
theorem uAz7_hi_34_128 [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 {s:ℕ} (dp:p.natDegree=e.natDegree+s) (hs:32 < s) (n16 : ¬ 16 ∣ s) :
 Independent34_128 e (e*linear η high5+p) (linear η low5):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,_,_,_,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,_,
  ll,tt,rr,ss,_,_,_,_,_,_,ej,_,em,en0,_,_,_,_,_,et⟩:=uASq_128 η
 rw [et,add_zero] at tt
 have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
 have dm:m.natDegree=0:=by rw [em];exact natDegree_C _
 have dn0:n.natDegree=0:=by rw [en0];exact natDegree_C _
 let L:=linear η low5
 have dl:L.natDegree=64:=udv η low5 6 unQ.1 unQ.2
 let V:=e*V₀ + p;let W:=e ^ 2*W₀ + p ^ 2-h*p*e
 have dv:V.natDegree=e.natDegree+s:=by
  have j0:=natDegree_mul en (nd_ne_zero dv0 (by decide))
  unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dp]
 have dw:W.natDegree=2*e.natDegree+2*s:=by
  have j0:=natDegree_mul (pow_ne_zero 2 en) (nd_ne_zero dw0 (by decide));rw [natDegree_pow] at j0
  have d0:=natDegree_pow p 2
  have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have x:(e ^ 2*W₀ + p ^ 2).natDegree=2*e.natDegree+2*s:=by
   rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
 have hsep1:(2*e.natDegree) % 32 ≠ (e.natDegree+V.natDegree) % 32:=by
  rw [dv];intro heq;apply n16;refine ⟨s / 16,?_⟩;omega
 have hsep2:(2*e.natDegree) % 32 ≠ W.natDegree % 32:=by
  rw [dw];intro heq;apply n16;refine ⟨s / 16,?_⟩;omega
 have hsep3:(e.natDegree+V.natDegree) % 32 ≠ W.natDegree % 32:=by
  rw [dv,dw];intro heq;apply n16;refine ⟨s / 16,?_⟩;omega
 exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
  (by omega) (by omega) hsep1 hsep2 hsep3
  da db dd dg dh dj dm dn0 pa pb pc pd pg ph pu pj pk pm pn ll tt
  (by dsimp only [V,L];rw [rr];ring)
  (by dsimp only [W,V,L];rw [add_pow_char _ _ 2,mul_pow,ss];ring)
theorem uAz7_64_34_128 [IsAlgClosed F] (η : BF64 →+* F) {e p p2:F[X]} (α β : F) (en:e ≠ 0)
 (hp:p=C α * linear η low5*e+C β * linear η coT32*e+p2)
 {s2:ℕ} (dp2:p2.natDegree=e.natDegree+s2)
 (hcase:(32 < s2/\s2 < 64/\¬ 16 ∣ s2)\/(16 < s2/\s2 < 32)) :
 Independent34_128 e (e*linear η high5+p) (linear η low5):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,_,_,_,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,_,
  ll,tt,rr,ss,eT,_,_,_,_,_,ej,_,em,en0,_,_,_,_,_,et⟩:=uASq_128 η
 rw [et,add_zero] at tt
 have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
 have dm:m.natDegree=0:=by rw [em];exact natDegree_C _
 have dn0:n.natDegree=0:=by rw [en0];exact natDegree_C _
 let L:=linear η low5
 have dl:L.natDegree=64:=udv η low5 6 unQ.1 unQ.2
 let a':=a+C α;let b':=b+C β
 let d':=d+(C α) ^ 2*j+(C β) ^ 2*n
 let g':=g+(C α) ^ 2+(C β) ^ 2*m
 let u':=u+(C α) ^ 2*k
 let V:=e*V₀ + p2
 let W:=e ^ 2*(W₀ + (C β) ^ 2*N)+p2 ^ 2-h*p2*e
 have hca2:udn128 ((C α) ^ 2):=by rw [pow_two];exact (udn128_C α).mul (udn128_C α)
 have hcb2:udn128 ((C β) ^ 2):=by rw [pow_two];exact (udn128_C β).mul (udn128_C β)
 have dca2:((C α) ^ 2).natDegree=0:=by rw [<- map_pow,natDegree_C]
 have dcb2:((C β) ^ 2).natDegree=0:=by rw [<- map_pow,natDegree_C]
 have da' : a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da,natDegree_C];omega))
 have db' : b'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [db,natDegree_C];omega))
 have dd' : d'.natDegree=0:=by
  have h1:((C α) ^ 2*j).natDegree<=0:=natDegree_mul_le.trans (by omega)
  have h2:((C β) ^ 2*n).natDegree<=0:=natDegree_mul_le.trans (by omega)
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dd.le h1)) h2))
 have dg' : g'.natDegree=0:=by
  have h2:((C β) ^ 2*m).natDegree<=0:=natDegree_mul_le.trans (by omega)
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dg.le dca2.le)) h2))
 have hs_gt16:16 < s2:=by rcases hcase with h | h <;> omega
 have dv:V.natDegree=e.natDegree+s2:=by
  have j0:=natDegree_mul en (nd_ne_zero dv0 (by decide))
  unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dp2]
 have dw:W.natDegree=2*e.natDegree+2*s2:=by
  have hWN:(W₀ + (C β) ^ 2*N).natDegree<=16:=
   (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have h1:(e ^ 2*(W₀ + (C β) ^ 2*N)).natDegree<=2*e.natDegree+16:=
   natDegree_mul_le.trans (by rw [natDegree_pow];omega)
  have d0:(p2 ^ 2).natDegree=2*e.natDegree+2*s2:=by rw [natDegree_pow,dp2];omega
  have low:(h*p2*e).natDegree<=2*e.natDegree+s2:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have x:(e ^ 2*(W₀ + (C β) ^ 2*N)+p2 ^ 2).natDegree=2*e.natDegree+2*s2:=by
   rw [natDegree_add_eq_right_of_natDegree_lt (by omega),d0]
  unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),x]
 have hn16 : ¬ 16 ∣ s2:=by
  rcases hcase with h | h
  ·exact h.2.2
  ·rintro ⟨q,hq⟩;omega
 have hsep1:(2*e.natDegree) % 32 ≠ (e.natDegree+V.natDegree) % 32:=by
  rw [dv];intro heq;apply hn16;refine ⟨s2 / 16,?_⟩;omega
 have hsep2:(2*e.natDegree) % 32 ≠ W.natDegree % 32:=by
  rw [dw];intro heq;apply hn16;refine ⟨s2 / 16,?_⟩;omega
 have hsep3:(e.natDegree+V.natDegree) % 32 ≠ W.natDegree % 32:=by
  rw [dv,dw];intro heq;apply hn16;refine ⟨s2 / 16,?_⟩;omega
 exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
  (by omega) (by omega) hsep1 hsep2 hsep3
  da' db' dd' dg' dh dj dm dn0
  (pa.add (udn128_C α)) (pb.add (udn128_C β)) pc
  ((pd.add (hca2.mul pj)).add (hcb2.mul pn))
  ((pg.add hca2).add (hcb2.mul pm)) ph (pu.add (hca2.mul pk)) pj pk pm pn ll tt
  (by dsimp only [V,L,a',b'];rw [hp,<- eT,rr];ring)
  (by dsimp only [W,V,L,d',g',u'];rw [hp,<- eT,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,ss,ll,tt];ring)
theorem uAz7_s64_W [IsAlgClosed F] (η : BF64 →+* F) {e p p2:F[X]} (α β κ γT0 c0:F) (en:e ≠ 0)
 (hp:p=C α * linear η low5*e+C β * linear η coT32*e+p2)
 {v w:ℕ} (hv1:0 < v) (hv2:v < 32) (hw1:0 < w) (hw2:w < 32) (hvw:v ≠ w)
 (dV:(e*linear η coV32+p2).natDegree=e.natDegree+v)
 (dW:(e ^ 2*(linear η coW32+(C β) ^ 2*linear η coN32)+p2 ^ 2 -
  C (η coh32)*p2*e-C κ * ((e*linear η coV32+p2)*e) -
  C γT0*(linear η coT32*e ^ 2)-C c0*e ^ 2).natDegree=2*e.natDegree+w) :
 Independent34_128 e (e*linear η high5+p) (linear η low5):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,_,_,_,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,_,
  ll,tt,rr,ss,eT,eV,eW,eN,_,_,ej,_,em,en0,_,_,_,eh,_,et⟩:=uASq_128 η
 rw [et,add_zero] at tt
 have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
 have dm:m.natDegree=0:=by rw [em];exact natDegree_C _
 have dn0:n.natDegree=0:=by rw [en0];exact natDegree_C _
 let L:=linear η low5
 have dl:L.natDegree=64:=udv η low5 6 unQ.1 unQ.2
 let a':=a+C α;let b':=b+C β
 let d':=d+(C α) ^ 2*j+(C β) ^ 2*n
 let g':=g+(C α) ^ 2+(C β) ^ 2*m+C γT0
 let h':=h+C κ
 let u':=u+(C α) ^ 2*k+C c0
 let V:=e*V₀ + p2
 let W:=e ^ 2*(W₀ + (C β) ^ 2*N)+p2 ^ 2-h*p2*e-C κ * (V*e)-C γT0*(T*e ^ 2)-C c0*e ^ 2
 have dv' : V.natDegree=e.natDegree+v:=by simpa [V,eV] using dV
 have dw' : W.natDegree=2*e.natDegree+w:=by simpa [W,V,eV,eW,eN,eT,eh] using dW
 have hca2:udn128 ((C α) ^ 2):=by rw [pow_two];exact (udn128_C α).mul (udn128_C α)
 have hcb2:udn128 ((C β) ^ 2):=by rw [pow_two];exact (udn128_C β).mul (udn128_C β)
 have dca2:((C α) ^ 2).natDegree=0:=by rw [<- map_pow,natDegree_C]
 have dcb2:((C β) ^ 2).natDegree=0:=by rw [<- map_pow,natDegree_C]
 have da' : a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da,natDegree_C];omega))
 have db' : b'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [db,natDegree_C];omega))
 have dd' : d'.natDegree=0:=by
  have h1:((C α) ^ 2*j).natDegree<=0:=natDegree_mul_le.trans (by omega)
  have h2:((C β) ^ 2*n).natDegree<=0:=natDegree_mul_le.trans (by omega)
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dd.le h1)) h2))
 have dg' : g'.natDegree=0:=by
  have h2:((C β) ^ 2*m).natDegree<=0:=natDegree_mul_le.trans (by omega)
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dg.le dca2.le)) h2)) (natDegree_C _).le))
 have dh' : h'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dh,natDegree_C];omega))
 exact grid34_128 en dl dt dn (nd_ne_zero dv' (by omega)) (nd_ne_zero dw' (by omega))
  (by omega) (by omega) (by rw [dv'];omega) (by rw [dw'];omega) (by rw [dv',dw'];omega)
  da' db' dd' dg' dh' dj dm dn0
  (pa.add (udn128_C α)) (pb.add (udn128_C β)) pc
  ((pd.add (hca2.mul pj)).add (hcb2.mul pn))
  (((pg.add hca2).add (hcb2.mul pm)).add (udn128_C γT0)) (ph.add (udn128_C κ))
  ((pu.add (hca2.mul pk)).add (udn128_C c0)) pj pk pm pn ll tt
  (by dsimp only [V,L,a',b'];rw [hp,<- eT,rr];ring)
  (by dsimp only [W,V,L,d',g',h',u'];rw [hp,<- eT,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,ss,ll,tt];ring)
private theorem linear_coeff_not_pow2 (η : BF64 →+* F) (xs:List BF64) (m:ℕ) (hm : ∀ k,m ≠ 2 ^ k) :
 (linear η xs).coeff m=0:=by
 have h : ∀ (l:List BF64) (k:ℕ),(ucw.leval (C.comp η) l (X ^ (2 ^ k))).coeff m=0:=by
  intro l;induction l with
  | nil => intro k;simp [ucw.leval]
  | cons a tl ih =>
   intro k
   simp only [ucw.leval,RingHom.comp_apply,coeff_add,coeff_C_mul_X_pow,<- pow_mul,
    show 2 ^ k*2=2 ^ (k+1) by ring]
   rw [if_neg (hm k),zero_add,ih (k+1)]
 simpa [linear] using h xs 0
theorem uAz7_34_128_Q [IsAlgClosed F] (η : BF64 →+* F) {e p Q:F[X]} (α : F) (en:e ≠ 0)
 (hp:p=C α * linear η coc32*e+Q)
 {s' : ℕ} (dq:Q.natDegree=e.natDegree+s')
 (hcase:(32 < s'/\s' < 64/\¬ 16 ∣ s')\/(8 < s'/\s' < 32/\¬ 4 ∣ s')\/s'=7) :
 Independent34_128 e (e*linear η high5+p) (linear η low5):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,_,_,_,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,_,
  ll,tt,rr,ss,eT,eV,eW,_,_,_,ej,_,em,en0,_,_,_,eh,_,et⟩:=uASq_128 η
 rw [et,add_zero] at tt
 have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
 have dm:m.natDegree=0:=by rw [em];exact natDegree_C _
 have dn0:n.natDegree=0:=by rw [en0];exact natDegree_C _
 let L:=linear η low5
 have dl:L.natDegree=64:=udv η low5 6 unQ.1 unQ.2
 have top_id:linear η coc32=linear η coR032+C (η cor032)*L+C (η cor132)*T+Polynomial.X ^ 128:=by
  let σ : BF64 →+* F[X]:=C.comp η
  change ucw.leval σ coc32 Polynomial.X=_
  rw [rowTop32_g5,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
  simp [L,eT,linear,ucw.leval,σ]
 have r2_id:(linear η coc32) ^ 2=linear η coWR32+C (η corh32)*V₀ +
  C (η cord32)*L+C (η corg32)*T+(linear η coru32) ^ 128:=by
  let σ : BF64 →+* F[X]:=C.comp η
  change (ucw.leval σ coc32 Polynomial.X) ^ 2=_
  rw [<- ucw.lsq,rowR232_g5,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,
   ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
  simp [L,eT,eV,linear,σ]
 let a':=a+C α * C (η cor032);let b':=b+C α * C (η cor132)
 let c':=c+C α * Polynomial.X ^ 128
 let d':=d+(C α) ^ 2*C (η cord32);let g':=g+(C α) ^ 2*C (η corg32)
 let u':=u+(C α) ^ 2*(linear η coru32) ^ 128
 let V0':=V₀ + C α * linear η coR032
 let W0':=W₀ + (C α) ^ 2*linear η coWR32+(C α) ^ 2*C (η corh32)*V₀ - h*C α * linear η coR032
 let V:=e*V0' + Q
 let W:=e ^ 2*W0' + Q ^ 2-h*Q*e
 have da' : a'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da,<- map_mul,natDegree_C];omega))
 have db' : b'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [db,<- map_mul,natDegree_C];omega))
 have dd' : d'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dd,<- map_pow,<- map_mul,natDegree_C];omega))
 have dg' : g'.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dg,<- map_pow,<- map_mul,natDegree_C];omega))
 have pa' : udn128 a':=pa.add ((udn128_C α).mul (udn128_C _))
 have pb' : udn128 b':=pb.add ((udn128_C α).mul (udn128_C _))
 have pc' : udn128 c':=pc.add ((udn128_C α).mul ⟨Polynomial.X,rfl⟩)
 have hca2:udn128 ((C α) ^ 2):=by rw [pow_two];exact (udn128_C α).mul (udn128_C α)
 have pd' : udn128 d':=pd.add (hca2.mul (udn128_C _))
 have pg' : udn128 g':=pg.add (hca2.mul (udn128_C _))
 have pu' : udn128 u':=pu.add (hca2.mul ⟨_,rfl⟩)
 have dR0:(linear η coR032).natDegree<=16:=ujC η coR032 4 (by decide)
 have dV0' : V0'.natDegree<=16:=(natDegree_add_le _ _).trans (max_le dv0.le ((natDegree_C_mul_le _ _).trans dR0))
 have dWR:(linear η coWR32).natDegree<=8:=ujC η coWR32 3 (by decide)
 have dW0' : W0'.natDegree<=16:=by
  have h1:((C α) ^ 2*linear η coWR32).natDegree<=8:=by rw [<- map_pow];exact (natDegree_C_mul_le _ _).trans dWR
  have h2:((C α) ^ 2*C (η corh32)*V₀).natDegree<=16:=by rw [<- map_pow,<- map_mul];exact (natDegree_C_mul_le _ _).trans dv0.le
  have h3:(h*C α * linear η coR032).natDegree<=16:=by rw [eh,<- map_mul];exact (natDegree_C_mul_le _ _).trans dR0
  unfold W0';exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) h2)) h3)
 have rv:e*linear η high5+p=V+(a' * L+b' * T+c')*e:=by dsimp only [V,V0',a',b',c',L];rw [hp,rr,top_id];ring
 have rw0:(e*linear η high5+p) ^ 2=W+h*(V*e)+(d' * L+g' * T+u')*e ^ 2:=by
  dsimp only [W,W0',V,V0',d',g',u',L];rw [hp,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,ss,r2_id];ring
 have hV0_16:V0'.coeff 16=η (atIndex coV32 4) + α * η (atIndex coR032 4):=by
  unfold V0';rw [eV,coeff_add,coeff_C_mul,show (16:ℕ)=2 ^ 4 by decide,uek,uek]
 have hV0_8:V0'.coeff 8=η (atIndex coV32 3) + α * η (atIndex coR032 3):=by
  unfold V0';rw [eV,coeff_add,coeff_C_mul,show (8:ℕ)=2 ^ 3 by decide,uek,uek]
 have hV0_8_if:V0'.coeff 16=0->V0'.coeff 8 ≠ 0:=by
  intro h16 h8
  rw [hV0_16] at h16;rw [hV0_8] at h8
  have hcomb : η (atIndex coV32 3*atIndex coR032 4+atIndex coV32 4*atIndex coR032 3)=0:=by
   simp only [map_add,map_mul]
   have h2:(2:F)=0:=CharTwo.two_eq_zero
   linear_combination η (atIndex coR032 4)*h8 + η (atIndex coR032 3)*h16 -
    (α * η (atIndex coR032 3) * η (atIndex coR032 4))*h2
  exact ((map_ne_zero η).mpr Vv3_nz_g5) hcomb
 rcases hcase with ⟨h32,h64,hn16⟩ | ⟨h8,h32,hn4⟩ | rfl
 ·have dv:V.natDegree=e.natDegree+s':=by
   have h1:(e*V0').natDegree<=e.natDegree+16:=natDegree_mul_le.trans (by omega)
   unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
  have dw:W.natDegree=2*e.natDegree+2*s':=by
   have h1:(e ^ 2*W0').natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw [natDegree_pow];omega)
   have h2:(Q ^ 2).natDegree=2*e.natDegree+2*s':=by rw [natDegree_pow,dq];omega
   have h3:(h*Q*e).natDegree<=2*e.natDegree+s':=natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
   unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_add_eq_right_of_natDegree_lt (by omega),h2];omega),
    natDegree_add_eq_right_of_natDegree_lt (by omega),h2]
  exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
   (by omega) (by omega)
   (by rw [dv];intro heq;apply hn16;refine ⟨s' / 16,?_⟩;omega)
   (by rw [dw];intro heq;apply hn16;refine ⟨s' / 16,?_⟩;omega)
   (by rw [dv,dw];intro heq;apply hn16;refine ⟨s' / 16,?_⟩;omega)
   da' db' dd' dg' dh dj dm dn0 pa' pb' pc' pd' pg' ph pu' pj pk pm pn ll tt rv rw0
 ·have dw:W.natDegree=2*e.natDegree+2*s':=by
   have h1:(e ^ 2*W0').natDegree<=2*e.natDegree+16:=natDegree_mul_le.trans (by rw [natDegree_pow];omega)
   have h2:(Q ^ 2).natDegree=2*e.natDegree+2*s':=by rw [natDegree_pow,dq];omega
   have h3:(h*Q*e).natDegree<=2*e.natDegree+s':=natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
   unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_add_eq_right_of_natDegree_lt (by omega),h2];omega),
    natDegree_add_eq_right_of_natDegree_lt (by omega),h2]
  by_cases hgt16:16 < s'
  ·have dv:V.natDegree=e.natDegree+s':=by
    have h1:(e*V0').natDegree<=e.natDegree+16:=natDegree_mul_le.trans (by omega)
    unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
   exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
    (by omega) (by omega) (by rw [dv];omega) (by rw [dw];omega) (by rw [dv,dw];omega)
    da' db' dd' dg' dh dj dm dn0 pa' pb' pc' pd' pg' ph pu' pj pk pm pn ll tt rv rw0
  ·have hs15:s' < 16:=by by_contra hge;apply hn4;refine ⟨4,?_⟩;omega
   by_cases hc16:V0'.coeff 16 ≠ 0
   ·have dV0e:V0'.natDegree=16:=le_antisymm dV0' (le_natDegree_of_ne_zero hc16)
    have dv:V.natDegree=e.natDegree+16:=by
     have h1:(e*V0').natDegree=e.natDegree+16:=by rw [natDegree_mul en (nd_ne_zero dV0e (by decide)),dV0e]
     unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
    exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
     (by omega) (by omega) (by rw [dv];omega) (by rw [dw];omega) (by rw [dv,dw];omega)
     da' db' dd' dg' dh dj dm dn0 pa' pb' pc' pd' pg' ph pu' pj pk pm pn ll tt rv rw0
   ·push Not at hc16
    have dV0_le8:V0'.natDegree<=8:=by
     apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
     by_cases hk16:k=16
     ·subst hk16;exact hc16
     ·by_cases hgt:16 < k
      ·exact coeff_eq_zero_of_natDegree_lt (by omega)
      ·unfold V0';rw [eV,coeff_add,coeff_C_mul,
        linear_coeff_not_pow2 η coV32 k (not_pow2_9_15 (by omega) (by omega)),
        linear_coeff_not_pow2 η coR032 k (not_pow2_9_15 (by omega) (by omega)),mul_zero,add_zero]
    have dv:V.natDegree=e.natDegree+s':=by
     have h1:(e*V0').natDegree<=e.natDegree+8:=natDegree_mul_le.trans (by omega)
     unfold V;rw [natDegree_add_eq_right_of_natDegree_lt (by omega),dq]
    exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
     (by omega) (by omega) (by rw [dv];omega) (by rw [dw];omega) (by rw [dv,dw];omega)
     da' db' dd' dg' dh dj dm dn0 pa' pb' pc' pd' pg' ph pu' pj pk pm pn ll tt rv rw0
 ·by_cases hc16:V0'.coeff 16 ≠ 0
  ·have dV0e:V0'.natDegree=16:=le_antisymm dV0' (le_natDegree_of_ne_zero hc16)
   have dv:V.natDegree=e.natDegree+16:=by
    have h1:(e*V0').natDegree=e.natDegree+16:=by rw [natDegree_mul en (nd_ne_zero dV0e (by decide)),dV0e]
    unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
   let κ:=W0'.coeff 16 / V0'.coeff 16
   let W0_adj:=W0' - C κ * V0'
   have dW0_adj:W0_adj.natDegree<=8:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
    by_cases hk16:k=16
    ·subst hk16;unfold W0_adj κ;rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hc16,sub_self]
    ·by_cases hgt:16 < k
     ·have h1:W0'.coeff k=0:=coeff_eq_zero_of_natDegree_lt (by omega)
      have h2:V0'.coeff k=0:=coeff_eq_zero_of_natDegree_lt (by omega)
      unfold W0_adj;rw [coeff_sub,coeff_C_mul,h1,h2,mul_zero,sub_zero]
     ·have hnp:=not_pow2_9_15 (k:=k) (by omega) (by omega)
      have hW0k:W0'.coeff k=0:=by
       unfold W0';rw [eW,eV,eh,<- map_pow,<- map_mul,<- map_mul]
       simp only [coeff_sub,coeff_add,coeff_C_mul,linear_coeff_not_pow2 η _ k hnp,mul_zero,add_zero,sub_zero]
      have hV0k:V0'.coeff k=0:=by
       unfold V0';rw [eV];simp only [coeff_add,coeff_C_mul,linear_coeff_not_pow2 η _ k hnp,mul_zero,add_zero]
      unfold W0_adj;rw [coeff_sub,coeff_C_mul,hW0k,hV0k,mul_zero,sub_zero]
   let W_adj:=W-C κ * (V*e)
   have hW_eq:W_adj=e ^ 2*W0_adj+Q ^ 2-(h+C κ)*Q*e:=by unfold W_adj W W0_adj V;ring
   have dw_adj:W_adj.natDegree=2*e.natDegree+14:=by
    have h1:(e ^ 2*W0_adj).natDegree<=2*e.natDegree+8:=natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have h2:(Q ^ 2).natDegree=2*e.natDegree+14:=by rw [natDegree_pow,dq];omega
    have h3:((h+C κ)*Q*e).natDegree<=2*e.natDegree+7:=by
     have dhc:(h+C κ).natDegree<=0:=(natDegree_add_le _ _).trans (by rw [dh,natDegree_C];omega)
     have h3a:((h+C κ)*Q).natDegree<=e.natDegree+7:=natDegree_mul_le.trans (by omega)
     exact natDegree_mul_le.trans (by omega)
    rw [hW_eq,natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_add_eq_right_of_natDegree_lt (by omega),h2];omega),
     natDegree_add_eq_right_of_natDegree_lt (by omega),h2]
   have dh' : (h+C κ).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dh,natDegree_C];omega))
   exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw_adj (by omega))
    (by omega) (by omega) (by rw [dv];omega) (by rw [dw_adj];omega) (by rw [dv,dw_adj];omega)
    da' db' dd' dg' dh' dj dm dn0 pa' pb' pc' pd' pg' (ph.add (udn128_C κ)) pu' pj pk pm pn ll tt rv
    (by unfold W_adj;linear_combination rw0)
  ·push Not at hc16
   have hc8:=hV0_8_if hc16
   have dV0e:V0'.natDegree=8:=by
    apply le_antisymm _ (le_natDegree_of_ne_zero hc8)
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
    by_cases hk16:k=16
    ·subst hk16;exact hc16
    ·by_cases hgt:16 < k
     ·exact coeff_eq_zero_of_natDegree_lt (by omega)
     ·have hnp:=not_pow2_9_15 (k:=k) (by omega) (by omega)
      unfold V0';rw [eV,coeff_add,coeff_C_mul,linear_coeff_not_pow2 η _ k hnp,
       linear_coeff_not_pow2 η _ k hnp,mul_zero,add_zero]
   have dv:V.natDegree=e.natDegree+8:=by
    have h1:(e*V0').natDegree=e.natDegree+8:=by rw [natDegree_mul en (nd_ne_zero dV0e (by decide)),dV0e]
    unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
   have hW0_16_nz:W0'.coeff 16 ≠ 0:=by
    intro h16
    have hW0_c:W0'.coeff 16=α ^ 2 * η corh32 * η (atIndex coV32 4) - η coh32 * α * η (atIndex coR032 4):=by
     have hw16:W₀.coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
     have hwr16:(linear η coWR32).coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
     unfold W0';rw [eV,eh,<- map_pow,<- map_mul,<- map_mul]
     simp only [coeff_sub,coeff_add,coeff_C_mul,hw16,hwr16,mul_zero,add_zero,zero_add]
     rw [show (16:ℕ)=2 ^ 4 by decide,uek,uek]
    rw [hW0_c] at h16;rw [hV0_16] at hc16
    have hv0nz : η (atIndex coV32 4) ≠ 0:=(map_ne_zero η).mpr coV0_c4_nz_g5
    have h2:(2:F)=0:=CharTwo.two_eq_zero
    have hprod : η (atIndex coV32 4) * η (corh32*atIndex coV32 4 ^ 2+coh32*atIndex coR032 4 ^ 2)=0:=by
     simp only [map_add,map_mul,map_pow]
     linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) η (atIndex coR032 4) ^ 2*h16 +
      (η corh32 * η (atIndex coV32 4)*(η (atIndex coV32 4) + α * η (atIndex coR032 4)) +
       η coh32 * η (atIndex coR032 4) ^ 2)*hc16
    rcases mul_eq_zero.mp hprod with hv0 | hbad
    ·exact hv0nz hv0
    ·exact ((map_ne_zero η).mpr W0_c16_nz_g5) hbad
   have dW0e:W0'.natDegree=16:=le_antisymm dW0' (le_natDegree_of_ne_zero hW0_16_nz)
   have dw:W.natDegree=2*e.natDegree+16:=by
    have h1:(e ^ 2*W0').natDegree=2*e.natDegree+16:=by
     rw [natDegree_mul (pow_ne_zero 2 en) (nd_ne_zero dW0e (by decide)),natDegree_pow,dW0e]
    have h2:(Q ^ 2).natDegree=2*e.natDegree+14:=by rw [natDegree_pow,dq];omega
    have h3:(h*Q*e).natDegree<=2*e.natDegree+7:=natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h1];omega),
     natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
   exact grid34_128 en dl dt dn (nd_ne_zero dv (by omega)) (nd_ne_zero dw (by omega))
    (by omega) (by omega) (by rw [dv];omega) (by rw [dw];omega) (by rw [dv,dw];omega)
    da' db' dd' dg' dh dj dm dn0 pa' pb' pc' pd' pg' ph pu' pj pk pm pn ll tt rv rw0
end Grid34_128_G5
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI ujy BF64CertsS64
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
section Transfer32_34_G5
private theorem uA3D_g5 (xs:List BF64) :
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw [e] at h;simpa using h
private theorem rect128_g5 {F:Type} [Field F] [CharP F 2] {S:Source F}
 {a b c d A B C D T U:ℕ} (u:Axis S a b c d T) (v:Axis S A B C D U)
 (m n k r M j q:ℕ) (t:T=2 ^ j*(k+1)) (t' : U=q*(k+1)) (odd:Odd q)
 (small:n < 2 ^ j) (rp:0 < r) (rl:r<=S.ℓ)
 (high:m*(d+T)+n*(D+U)+k < (M+1)*r)
 (count:(m*c+n*C+k+1)*r < (m+1)*(n+1)*(k+1)):Cut S M:=by
 apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only [t,t',mul_zero,add_zero,<- mul_assoc,<- add_mul] at eq
 have ex:=congrArg (fun b:ℕ => b % (k+1)) eq
 rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
  Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
 rw [ex] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega) (Nat.add_right_cancel eq)
 have code:l.val*q ≡ l'.val*q [MOD 2 ^ j]:=by
  have e:=congrArg (fun b:ℕ => b % (2 ^ j)) eq
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e;exact e
 have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
  ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
 rw [ll] at eq
 have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2 ^ j) (Nat.add_right_cancel eq)
 ext <;> dsimp only <;> omega
private theorem u4e_shift_g5 {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p h' p' : F[X]}
 (f:Frame S 128 16384 h l p) (hh' : AddPoly h') (ej' : S.J=S.e*h' + p')
 (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree<=c') :
 Packed S 1 0 c' (1:F[X])/\Packed S 1 0 c' h':=by
 have e0:Packed S 1 0 c' (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc'),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c' h':=by
  refine ⟨here S.e*C h' - here p',?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc'
   exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact (here_deg S.e).trans (le_max_left _ _)))
    ((here_deg p').trans (le_max_right _ _))
  ·intro R _ _ σ x y nil hJ hU he
   rw [ej',eval₂_add,eval₂_mul] at hJ
   simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
   change S.e.eval₂ σ x*(h'.eval₂ σ (x+y))=_
   rw [hh' R σ x y];linear_combination hJ
 exact ⟨e0,e1⟩
private theorem add_poly_scale_g5 {F:Type} [Field F] [CharP F 2] (α : F) {q:F[X]} (hq:AddPoly q) :
 AddPoly (C α * q):=by
 intro R _ _ σ x y
 rw [eval₂_mul,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_C,hq R σ x y,mul_add]
private theorem add_poly_add_g5 {F:Type} [Field F] [CharP F 2] {a b:F[X]} (ha:AddPoly a) (hb:AddPoly b) :
 AddPoly (a+b):=by
 intro R _ _ σ x y
 rw [eval₂_add,eval₂_add,eval₂_add,ha R σ x y,hb R σ x y];ring
private theorem axes_128_g5 {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
 (f:Frame S 128 16384 h l p) (hd:h.natDegree=16384)
 (s c:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0 < s) (cc:p.natDegree<=c) :
 Axis S 1 0 c 0 16384/\Axis S 0 128 0 (128*S.e.natDegree) (128*s):=by
 obtain ⟨a,b⟩:=f.u4e hd (by decide) c (by omega)
 have hn:h ≠ 0:=fun hz => by rw [hz,natDegree_zero] at hd;omega
 have tt:=f.top
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 rw [f.len] at pu pv
 exact ⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
  ⟨⟨S.e ^ 128,pow_ne_zero _ f.en,by rw [natDegree_pow],pv⟩,
   ⟨S.U,f.un,by omega,pu⟩⟩⟩
private theorem high5_split_32_g5 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
 linear η high5-(linear η umz.coc32) ^ 128=
  linear η umz.coV32+C (η umz.coa32)*linear η low5+C (η umz.cob32)*linear η umz.coT32:=by
 have h1:high5=plus (plus (plus umz.coV32 (scale umz.coa32 low5)) (scale umz.cob32 umz.coT32))
  (shift 7 umz.coc32):=by decide +kernel
 have h2:linear η high5=linear η umz.coV32+C (η umz.coa32)*linear η low5 +
  C (η umz.cob32)*linear η umz.coT32+(linear η umz.coc32) ^ 128:=by
  let σ : BF64 →+* F[X]:=C.comp η
  change ucw.leval σ high5 Polynomial.X=_
  rw [h1,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift];rfl
 rw [h2,add_sub_cancel_right]
private theorem coc32_deg_g5 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
 (linear η umz.coc32).natDegree=128/\(linear η umz.coc32).leadingCoeff=1:=by
 have hd:(linear η umz.coc32).natDegree=128:=udv η umz.coc32 7 (by decide) (by decide +kernel)
 refine ⟨hd,?_⟩
 rw [leadingCoeff,hd,show (128:ℕ)=2 ^ 7 by decide,uek]
 have h1:atIndex umz.coc32 7=1:=by decide +kernel
 rw [h1,map_one]
private theorem coc32_sub_X128_deg_g5 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
 (linear η umz.coc32-Polynomial.X ^ 128).natDegree<=64:=by
 have h1:umz.coc32=plus (plus (plus umz.coR032 (scale umz.cor032 low5)) (scale umz.cor132 umz.coT32))
  (shift 7 [1]):=by decide +kernel
 have h2:linear η umz.coc32-Polynomial.X ^ 128=
  linear η umz.coR032+C (η umz.cor032)*linear η low5+C (η umz.cor132)*linear η umz.coT32:=by
  let σ : BF64 →+* F[X]:=C.comp η
  have hs:linear η umz.coc32=linear η umz.coR032+C (η umz.cor032)*linear η low5 +
   C (η umz.cor132)*linear η umz.coT32+Polynomial.X ^ 128:=by
   change ucw.leval σ umz.coc32 Polynomial.X=_
   rw [h1,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
   simp [linear,ucw.leval,σ]
  rw [hs,add_sub_cancel_right]
 rw [h2]
 have d1:(linear η umz.coR032).natDegree<=16:=ujC η umz.coR032 4 (by decide)
 have d2:(C (η umz.cor032)*linear η low5).natDegree<=64:=
  (natDegree_C_mul_le _ _).trans (udv η low5 6 unQ.1 unQ.2).le
 have d3:(C (η umz.cor132)*linear η umz.coT32).natDegree<=32:=
  (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
 exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
private theorem coeff_sq_even {F:Type} [Field F] [CharP F 2] (A:F[X]) (m:ℕ) :
 (A ^ 2).coeff (2*m)=(A.coeff m) ^ 2:=by
 induction A using Polynomial.induction_on' with
 | add p q hp hq =>
  rw [add_pow_char _ _ 2,coeff_add,coeff_add,add_pow_char _ _ 2,hp,hq]
 | monomial n c =>
  rw [pow_two,monomial_mul_monomial,coeff_monomial,coeff_monomial]
  by_cases h:n=m
  ·subst h;simp [show n+n=2*n by omega,pow_two]
  ·simp [show n+n ≠ 2*m by omega,h]
private theorem coeff_sq_odd {F:Type} [Field F] [CharP F 2] (A:F[X]) (m:ℕ) :
 (A ^ 2).coeff (2*m+1)=0:=by
 induction A using Polynomial.induction_on' with
 | add p q hp hq =>
  rw [add_pow_char _ _ 2,coeff_add,hp,hq,add_zero]
 | monomial n c =>
  rw [pow_two,monomial_mul_monomial,coeff_monomial]
  simp [show n+n ≠ 2*m+1 by omega]
private theorem cok32_eq_sing_g5:umz.cok32=[atIndex umz.cok32 0]:=by decide +kernel
private theorem coc32_top_eq_g5:umz.coc32=plus (plus (plus umz.coR032 (scale umz.cor032 low5)) (scale umz.cor132 umz.coT32)) (shift 7 [1]):=by
 decide +kernel
private theorem linear_coeff_not_pow2_g5 {F:Type} [Field F] [CharP F 2] (η : BF64 →+* F)
 (xs:List BF64) (m:ℕ) (hm : ∀ k,m ≠ 2 ^ k):(linear η xs).coeff m=0:=by
 have h : ∀ (l:List BF64) (k:ℕ),(ucw.leval (C.comp η) l (X ^ (2 ^ k))).coeff m=0:=by
  intro l;induction l with
  | nil => intro k;simp [ucw.leval]
  | cons a tl ih =>
   intro k
   simp only [ucw.leval,RingHom.comp_apply,coeff_add,coeff_C_mul_X_pow,<- pow_mul,
    show 2 ^ k*2=2 ^ (k+1) by ring]
   rw [if_neg (hm k),zero_add,ih (k+1)]
 simpa [linear] using h xs 0
private theorem s64_gU_axis {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
 (η : BF64 →+* F) {A:Source F} {pL p2 h_base:F[X]} (f:Frame A 128 16384 (linear η high5) (linear η low5) pL)
 (α β : F) (hα : α ≠ 0) (hp:pL=C α * linear η low5*A.e+C β * linear η umz.coT32*A.e+p2)
 (c_h:ℕ) (p1_h:Packed A 1 0 c_h (1:F[X])) (ph_h:Packed A 1 0 c_h h_base)
 (hd_diff:(h_base-linear η high5).natDegree<=64)
 {d:ℕ} (hd2:2<=d)
 (hD_deg:(p2 ^ 2+C (α * (η hStar+(β / α) ^ 2 * η umz.con32))*p2*A.e +
  (C (α ^ 2*(η c1Const+(β / α) * η hStar+(β / α) ^ 2 * η umz.com32+(β / α) ^ 3 * η umz.con32)) *
   linear η umz.coT32+C (β ^ 2)*linear η umz.coN32 +
   C (α ^ 2 * η ckEff)*linear η umz.coR032)*A.e ^ 2).natDegree=2*A.e.natDegree+d) :
 Axis A 1 256 c_h (256*A.e.natDegree) (128*d):=by
 let y:=β / α
 have hβ : β=α * y:=(mul_div_cancel₀ β hα).symm
 let γ1:=α * (η hStar+y ^ 2 * η umz.con32)
 let γT:=α ^ 2*(η c1Const+y * η hStar+y ^ 2 * η umz.com32+y ^ 3 * η umz.con32)
 let D:=p2 ^ 2+C γ1*p2*A.e +
  (C γT*linear η umz.coT32+C (β ^ 2)*linear η umz.coN32+C (α ^ 2 * η ckEff)*linear η umz.coR032)*A.e ^ 2
 let gU:=A.U ^ 2+C (α ^ 256*(η ckEff) ^ 128)*(h_base*A.e ^ 256)+C (γ1 ^ 128)*(A.U*A.e ^ 128)
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,_,_,_,_,t,
  dt,dv0,_,dn,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
  ll,tt,rr,_,eT,eV,_,eN,ea,eb,ej,ek,em,en0,ec,_,_,_,_,et⟩:=umz.uASq_128 η
 rw [et,add_zero] at tt
 have hck_eq:k=C (η ckEff)*X ^ 128:=by
  rw [ek]
  have hlin:linear η umz.cok32=C (η (atIndex umz.cok32 0))*X:=by
   conv_lhs => rw [cok32_eq_sing_g5]
   simp [linear,ucw.leval]
  rw [hlin,mul_pow,<- C.map_pow];congr 2;rw [ckEff,map_pow]
 have hcoc_eq:linear η umz.coc32=linear η umz.coR032+C (η umz.cor032)*linear η low5 +
  C (η umz.cor132)*linear η umz.coT32+X ^ 128:=by
  let σ : BF64 →+* F[X]:=C.comp η
  change ucw.leval σ umz.coc32 Polynomial.X=_
  rw [coc32_top_eq_g5,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
  simp [linear,ucw.leval,σ]
 let h_diff:=h_base-linear η high5
 let tail:=(linear η low5) ^ 2 +
  C (α ^ 256*(η ckEff) ^ 128)*(V₀ + a*linear η low5+b*T+h_diff) +
  C (γ1 ^ 128)*linear η low5
 have hgU_eq:gU=D ^ 128+tail*A.e ^ 256:=by
  have hpow128 (P Q:F[X]):(P+Q) ^ 128=P ^ 128+Q ^ 128:=by
   rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2]
  have hU:A.U=(linear η low5+C (α ^ 128)*(linear η low5) ^ 128+C (β ^ 128)*T ^ 128)*A.e ^ 128+p2 ^ 128:=by
   rw [f.eu,f.len,hp,<- eT,hpow128,hpow128,mul_pow,mul_pow,mul_pow,mul_pow,<- C.map_pow,<- C.map_pow]
   ring
  have hU2:A.U ^ 2=((linear η low5) ^ 2+C (α ^ 256)*((linear η low5) ^ 2) ^ 128 +
   C (β ^ 256)*(T ^ 2) ^ 128)*A.e ^ 256+(p2 ^ 2) ^ 128:=by
   rw [hU,add_pow_char _ _ 2,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2,
    mul_pow,mul_pow,<- C.map_pow,<- C.map_pow]
   have p1:((linear η low5) ^ 128) ^ 2=((linear η low5) ^ 2) ^ 128:=by rw [<- pow_mul,mul_comm,pow_mul]
   have p2' : (T ^ 128) ^ 2=(T ^ 2) ^ 128:=by rw [<- pow_mul,mul_comm,pow_mul]
   have p3:(p2 ^ 128) ^ 2=(p2 ^ 2) ^ 128:=by rw [<- pow_mul,mul_comm,pow_mul]
   have p4:(A.e ^ 128) ^ 2=A.e ^ 256:=by rw [<- pow_mul]
   rw [p1,p2',p3,p4];ring
  have hX128:(X ^ 128:F[X]) ^ 128=linear η high5+V₀ + a*linear η low5+b*T +
   (linear η umz.coR032) ^ 128+C ((η umz.cor032) ^ 128)*(linear η low5) ^ 128 +
   C ((η umz.cor132) ^ 128)*T ^ 128:=by
   have hc128:(linear η umz.coc32) ^ 128=(linear η umz.coR032) ^ 128 +
    C ((η umz.cor032) ^ 128)*(linear η low5) ^ 128 +
    C ((η umz.cor132) ^ 128)*T ^ 128+(X ^ 128) ^ 128:=by
    rw [hcoc_eq,<- eT,hpow128,hpow128,hpow128,mul_pow,mul_pow,<- C.map_pow,<- C.map_pow]
   have hr' : linear η high5=V₀ + a*linear η low5+b*T+(linear η umz.coc32) ^ 128:=by
    rw [<- ec];exact rr
   generalize (linear η umz.coc32) ^ 128=c128 at *;generalize (linear η umz.coR032) ^ 128=R128 at *
   generalize (linear η low5) ^ 128=L128 at *;generalize T ^ 128=T128 at *;generalize (X ^ 128:F[X]) ^ 128=X128 at *
   linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hr' + hc128
  have hL2_128:((linear η low5) ^ 2) ^ 128=T ^ 128+C ((η umz.coj32) ^ 128)*(linear η low5) ^ 128 +
   C ((η ckEff) ^ 128)*(X ^ 128) ^ 128:=by
   rw [ll,ej,hck_eq,hpow128,hpow128,mul_pow,mul_pow,<- C.map_pow,<- C.map_pow]
  have hT2_128:(T ^ 2) ^ 128=N ^ 128+C ((η umz.com32) ^ 128)*T ^ 128 +
   C ((η umz.con32) ^ 128)*(linear η low5) ^ 128:=by
   rw [tt,em,en0,hpow128,hpow128,mul_pow,mul_pow,<- C.map_pow,<- C.map_pow]
  have hD128:D ^ 128=(p2 ^ 2) ^ 128+C (γ1 ^ 128)*p2 ^ 128*A.e ^ 128 +
   (C (γT ^ 128)*T ^ 128+C (β ^ 256)*N ^ 128+C (α ^ 256*(η ckEff) ^ 128)*(linear η umz.coR032) ^ 128)*A.e ^ 256:=by
   unfold D;rw [<- eT,<- eN,hpow128,hpow128,mul_pow,mul_pow,mul_pow,
    hpow128,hpow128,mul_pow,mul_pow,mul_pow,<- C.map_pow,<- C.map_pow,<- C.map_pow,<- C.map_pow,
    show (A.e ^ 2) ^ 128=A.e ^ 256 by rw [<- pow_mul],
    show (β ^ 2) ^ 128=β ^ 256 by rw [<- pow_mul],
    show (α ^ 2 * η ckEff) ^ 128=α ^ 256*(η ckEff) ^ 128 by rw [mul_pow,<- pow_mul]]
  have h_cL : α ^ 256*((η umz.coj32) ^ 128+(η ckEff) ^ 128*(η umz.cor032) ^ 128) +
   β ^ 256*(η umz.con32) ^ 128 + γ1 ^ 128 * α ^ 128=0:=by
   have h0 : α ^ 2 * η hStar + β ^ 2 * η umz.con32 + γ1 * α=0:=by
    dsimp only [γ1];rw [hβ]
    linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   have h128:=congrArg (· ^ 128) h0
   rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
    zero_pow (by decide)] at h128
   have hhs : η hStar=η umz.coj32 + η ckEff * η umz.cor032:=by simp [hStar]
   rw [hhs,mul_pow,add_pow_char_pow _ _ 2] at h128
   simp only [mul_pow,<- pow_mul] at h128
   simpa only [show 2 ^ 7=128 by decide,show 2*128=256 by decide] using h128
  have h_cT : α ^ 256*(1+(η ckEff) ^ 128*(η umz.cor132) ^ 128) +
   β ^ 256*(η umz.com32) ^ 128 + γ1 ^ 128 * β ^ 128=γT ^ 128:=by
   have h0 : α ^ 2 * η c1Const + β ^ 2 * η umz.com32 + γ1 * β=γT:=by
    dsimp only [γ1,γT];rw [hβ];ring
   have h128:=congrArg (· ^ 128) h0
   rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2] at h128
   have hc1 : η c1Const=1 + η ckEff * η umz.cor132:=by simp [c1Const]
   rw [hc1,mul_pow,add_pow_char_pow _ _ 2,one_pow] at h128
   simp only [mul_pow,<- pow_mul] at h128
   simpa only [show 2 ^ 7=128 by decide,show 2*128=256 by decide] using h128
  have hhb:h_base=linear η high5+h_diff:=by unfold h_diff;ring
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  unfold gU tail
  rw [hU2,hU,hL2_128,hX128,hT2_128,hD128,hhb]
  have hCL:C (α ^ 256*((η umz.coj32) ^ 128+(η ckEff) ^ 128*(η umz.cor032) ^ 128) +
   β ^ 256*(η umz.con32) ^ 128 + γ1 ^ 128 * α ^ 128)=0:=by rw [h_cL,map_zero]
  have hCT:C (α ^ 256*(1+(η ckEff) ^ 128*(η umz.cor132) ^ 128) +
   β ^ 256*(η umz.com32) ^ 128 + γ1 ^ 128 * β ^ 128)=C (γT ^ 128):=by rw [h_cT]
  simp only [map_add,map_mul,map_one] at hCL hCT
  have h_e256:A.e ^ 128*A.e ^ 128=A.e ^ 256:=by rw [<- pow_add]
  have hcm:C (α ^ 256*(η ckEff) ^ 128)=C (α ^ 256)*C ((η ckEff) ^ 128):=map_mul C _ _
  simp only [hcm]
  generalize (linear η low5) ^ 128=L128 at *;generalize (T ^ 128)=T128 at *
  generalize (A.e ^ 128)=e128 at *;generalize (A.e ^ 256)=e256 at *
  generalize (p2 ^ 128)=p128 at *;generalize ((p2 ^ 2) ^ 128)=p2128 at *
  generalize (N ^ 128)=N128 at *;generalize ((linear η umz.coR032) ^ 128)=R128 at *
  generalize (C (α ^ 128))=ca128 at *;generalize (C (α ^ 256))=ca256 at *
  generalize (C (β ^ 128))=cb128 at *;generalize (C (β ^ 256))=cb256 at *
  generalize (C (γ1 ^ 128))=cg1 at *;generalize (C (γT ^ 128))=cgT at *
  generalize (C ((η ckEff) ^ 128))=cck at *
  linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   L128*e256*hCL+T128*e256*hCT+(cg1*(linear η low5+ca128*L128+cb128*T128))*h_e256
 have hdl:(linear η low5).natDegree=64:=udv η low5 6 unQ.1 unQ.2
 have htail_deg:(tail*A.e ^ 256).natDegree<=256*A.e.natDegree+128:=by
  have t1:((linear η low5) ^ 2).natDegree<=128:=by rw [natDegree_pow,hdl]
  have t2:(V₀ + a*linear η low5+b*T+h_diff).natDegree<=64:=by
   have ha:(a*linear η low5).natDegree<=64:=by rw [ea];exact (natDegree_C_mul_le _ _).trans hdl.le
   have hb:(b*T).natDegree<=32:=by rw [eb];exact (natDegree_C_mul_le _ _).trans dt.le
   exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by omega) ha)) (by omega))) hd_diff)
  have t3:(C (α ^ 256*(η ckEff) ^ 128)*(V₀ + a*linear η low5+b*T+h_diff)).natDegree<=64:=
   (natDegree_C_mul_le _ _).trans t2
  have t4:(C (γ1 ^ 128)*linear η low5).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
  have dt' : tail.natDegree<=128:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 (by omega))) (by omega))
  exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
 have hgU_deg:gU.natDegree=256*A.e.natDegree+128*d:=by
  have hD128d:(D ^ 128).natDegree=256*A.e.natDegree+128*d:=by rw [natDegree_pow,hD_deg];omega
  rw [hgU_eq,natDegree_add_eq_left_of_natDegree_lt (by omega),hD128d]
 have hgUn:gU ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hgU_deg;omega
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 rw [f.len] at pu pv
 have pv2:Packed A 0 256 0 (A.e ^ 256):=by
  have q:=pv.mul pv
  simpa only [<- pow_add,show 128+128=256 by decide,add_zero] using q
 have pu2:Packed A 0 256 0 (A.U ^ 2):=by
  have q:=pu.mul pu
  simpa only [<- pow_two,show 128+128=256 by decide,add_zero] using q
 have puv:Packed A 0 256 0 (A.U*A.e ^ 128):=by
  have q:=pu.mul pv
  simpa only [show 128+128=256 by decide,add_zero] using q
 have pg0:Packed A 1 256 c_h (A.e ^ 256):=by
  simpa only [one_mul,add_zero,zero_add] using p1_h.mul pv2
 have pg1:Packed A 1 256 c_h gU:=by
  apply Packed.add
  ·apply Packed.add
   ·simpa only [one_mul,add_zero,zero_add] using p1_h.mul pu2
   ·apply Packed.scale
    simpa only [add_zero,zero_add] using ph_h.mul pv2
  ·apply Packed.scale
   simpa only [one_mul,add_zero,zero_add] using p1_h.mul puv
 exact ⟨⟨A.e ^ 256,pow_ne_zero _ f.en,by rw [natDegree_pow],pg0⟩,⟨gU,hgUn,hgU_deg,pg1⟩⟩
private theorem s64_close_D {A:Source L} {R:Finset L} {pL p2:L[X]}
 (η : BF64 →+* L) (raw:Frame A 128 16384 (linear η high5) (linear η low5) pL)
 (rt:Joint A R) (hd:(linear η high5).natDegree=16384)
 (hlo:16384 < A.U.natDegree) (hhi:A.U.natDegree < 32768)
 (hs64:A.U.natDegree=128*A.e.natDegree+8192)
 (α β : L) (hα : α ≠ 0)
 (hp:pL=C α * linear η low5*A.e+C β * linear η umz.coT32*A.e+p2)
 (dp2:p2.natDegree<=A.e.natDegree+16) :
 704*R.card<=2097152+203*A.U.natDegree\/100*R.card<=45*A.U.natDegree:=by
 let c:=A.U.natDegree / 128
 have hc:128<=c/\c<=255/\A.e.natDegree=c-64:=by unfold c;omega
 have he_pos:64<=A.e.natDegree:=by omega
 let hL:=linear η low5;let hT:=linear η umz.coT32
 let hV0:=linear η umz.coV32;let hW0:=linear η umz.coW32
 let hN:=linear η umz.coN32;let hR0:=linear η umz.coR032
 have dL:hL.natDegree=64:=udv η low5 6 unQ.1 unQ.2
 have dT:hT.natDegree=32:=udv η umz.coT32 5 (by decide) (by decide +kernel)
 have dV0:hV0.natDegree=16:=udv η umz.coV32 4 (by decide) (by decide +kernel)
 have dW0:hW0.natDegree=8:=udv η umz.coW32 3 (by decide) (by decide +kernel)
 have dN:hN.natDegree<=16:=ujC η umz.coN32 4 (by decide)
 have dR0:hR0.natDegree<=16:=ujC η umz.coR032 4 (by decide)
 let A0:=p2 / A.e;let B0:=p2 % A.e
 have hp2_eq:p2=A.e*A0+B0:=(EuclideanDomain.div_add_mod p2 A.e).symm
 have hB0_deg:B0.natDegree < A.e.natDegree:=by
  by_cases hB0z:B0=0
  ·rw [hB0z,natDegree_zero];omega
  ·exact Polynomial.natDegree_lt_natDegree hB0z (Polynomial.degree_mod_lt p2 raw.en)
 have hA0_deg:A0.natDegree<=16:=by
  by_cases hA0z:A0=0
  ·rw [hA0z,natDegree_zero];omega
  ·have h1:A.e*A0=p2-B0:=by rw [hp2_eq];ring
   have h2:(A.e*A0).natDegree=A.e.natDegree+A0.natDegree:=natDegree_mul raw.en hA0z
   have h3:(p2-B0).natDegree<=A.e.natDegree+16:=(natDegree_sub_le _ _).trans (max_le dp2 (by omega))
   rw [h1] at h2;omega
 let y:=β / α
 let γ1:=α * (η hStar+y ^ 2 * η umz.con32)
 let γT:=α ^ 2*(η c1Const+y * η hStar+y ^ 2 * η umz.com32+y ^ 3 * η umz.con32)
 let Q_D:=A0 ^ 2+C γ1*A0+C γT*hT+C (β ^ 2)*hN+C (α ^ 2 * η ckEff)*hR0
 let D:=p2 ^ 2+C γ1*p2*A.e+(C γT*hT+C (β ^ 2)*hN+C (α ^ 2 * η ckEff)*hR0)*A.e ^ 2
 have hD_split:D=A.e ^ 2*Q_D+(B0 ^ 2+C γ1*B0*A.e):=by
  unfold D Q_D;rw [hp2_eq,add_pow_char _ _ 2,mul_pow];ring
 have hBtail (μ : L):(B0 ^ 2+C μ * B0*A.e).natDegree < 2*A.e.natDegree:=by
  have t1:(B0 ^ 2).natDegree < 2*A.e.natDegree:=by rw [natDegree_pow];omega
  have t2:(C μ * B0*A.e).natDegree < 2*A.e.natDegree:=
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl)).trans_lt (by omega)
  exact (natDegree_add_le _ _).trans_lt (max_lt t1 t2)
 have hD_deg_of_QD (hQnz:Q_D ≠ 0):D.natDegree=2*A.e.natDegree+Q_D.natDegree:=by
  have h1:(A.e ^ 2*Q_D).natDegree=2*A.e.natDegree+Q_D.natDegree:=by
   rw [natDegree_mul (pow_ne_zero 2 raw.en) hQnz,natDegree_pow]
  rw [hD_split,natDegree_add_eq_left_of_natDegree_lt ((hBtail γ1).trans_le (by omega)),h1]
 have hQD_le32:Q_D.natDegree<=32:=by
  have t1:(A0 ^ 2).natDegree<=32:=by rw [natDegree_pow];omega
  have t2:(C γ1*A0).natDegree<=16:=(natDegree_C_mul_le _ _).trans hA0_deg
  have t3:(C γT*hT).natDegree<=32:=(natDegree_C_mul_le _ _).trans dT.le
  have t4:(C (β ^ 2)*hN).natDegree<=16:=(natDegree_C_mul_le _ _).trans dN
  have t5:(C (α ^ 2 * η ckEff)*hR0).natDegree<=16:=(natDegree_C_mul_le _ _).trans dR0
  unfold Q_D
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 (by omega))) t3)) (by omega))) (by omega))
 let h_s:=linear η high5+C α * hL+C β * hT
 have hh_s:AddPoly h_s:=
  add_poly_add_g5 (add_poly_add_g5 raw.high (add_poly_scale_g5 α raw.low))
   (add_poly_scale_g5 β (add_linear _ _))
 have ej_s:A.J=A.e*h_s+p2:=by rw [raw.ej,hp];unfold h_s hL hT;ring
 have dh_s:h_s.natDegree=16384:=by
  have l1:(C α * hL+C β * hT).natDegree<=64:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans dL.le) ((natDegree_C_mul_le _ _).trans (by omega)))
  have hs' : h_s=linear η high5+(C α * hL+C β * hT):=by unfold h_s;ring
  rw [hs',natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
 have hsn:h_s ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dh_s;omega
 have hdiff_s:(h_s-linear η high5).natDegree<=64:=by
  have heq:h_s-linear η high5=C α * hL+C β * hT:=by unfold h_s;ring
  rw [heq];exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans dL.le)
   ((natDegree_C_mul_le _ _).trans (by omega)))
 let c':=c-48
 have hc' : c'<=207/\A.e.natDegree+16=c':=by unfold c';omega
 obtain ⟨p1_s,ph_s⟩:=u4e_shift_g5 raw hh_s ej_s c' (by omega)
 let u' : Axis A 1 0 c' 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,p1_s⟩,⟨h_s,hsn,dh_s,ph_s⟩⟩
 obtain ⟨_,v⟩:=axes_128_g5 raw hd 64 c (by have:=raw.top;omega) (by decide) (by have:=raw.top;unfold c;omega)
 have hV_split:A.e*hV0+p2=A.e*(hV0+A0)+B0:=by rw [hp2_eq];ring
 have hV_deg_of (hVA:(hV0+A0).natDegree ≠ 0):(A.e*hV0+p2).natDegree=A.e.natDegree+(hV0+A0).natDegree:=by
  have hnz:hV0+A0 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hVA;exact hVA rfl
  have h1:(A.e*(hV0+A0)).natDegree=A.e.natDegree+(hV0+A0).natDegree:=natDegree_mul raw.en hnz
  rw [hV_split,natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
 have hVA_le16:(hV0+A0).natDegree<=16:=(natDegree_add_le _ _).trans (max_le dV0.le hA0_deg)
 have inj3 (m w step:ℕ) (hstep:step*(w+1)=8192) (hpos:0 < step) :
  Function.Injective (fun z:Fin (m+1) × Fin 2 × Fin (w+1) × Fin step =>
   z.1.val*16384+z.2.1.val*8192+z.2.2.1.val*step+z.2.2.2.val):=by
  rintro ⟨i,l,j,x⟩ ⟨i',l',j',x'⟩ eq
  dsimp only at eq
  have hl:=l.isLt;have hl':=l'.isLt;have hj:=j.isLt;have hj':=j'.isLt
  have hx:=x.isLt;have hx':=x'.isLt
  have hbx:j.val*step+x.val < 8192:=by
   have:j.val*step+x.val < (j.val+1)*step:=by rw [add_mul,one_mul];omega
   have:(j.val+1)*step<=(w+1)*step:=Nat.mul_le_mul_right step (by omega)
   linarith
  have hbx' : j'.val*step+x'.val < 8192:=by
   have:j'.val*step+x'.val < (j'.val+1)*step:=by rw [add_mul,one_mul];omega
   have:(j'.val+1)*step<=(w+1)*step:=Nat.mul_le_mul_right step (by omega)
   linarith
  have hil:2*i.val+l.val=2*i'.val+l'.val:=by omega
  have hjx:j.val*step+x.val=j'.val*step+x'.val:=by omega
  have hx_eq:x.val=x'.val:=by
   have:=congrArg (· % step) hjx
   rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at this;exact this
  have hj_eq:j.val=j'.val:=Nat.eq_of_mul_eq_mul_right hpos (by omega)
  ext <;> dsimp only <;> omega
 by_cases h32:Q_D.natDegree=32
 ·have hQnz:Q_D ≠ 0:=by intro hz;rw [hz,natDegree_zero] at h32;omega
  have vg:=s64_gU_axis η raw α β hα hp c' p1_s ph_s hdiff_s (d:=32) (by decide) ((hD_deg_of_QD hQnz).trans (by omega))
  have hcnt:(4*c' + 1*0+1*c' + 4095+1)*15 < (4+1)*(1+1)*(1+1)*(4095+1):=by
   clear * - hc';omega
  have cut:Cut A ((4*16384+A.U.natDegree+(2*A.U.natDegree-12288)+4095) / 15):=
   grid u' v vg 4 1 1 4095 15 _ (by decide) (by rw [raw.len];decide)
    (by simpa using inj3 4 1 4096 (by decide) (by decide))
    (by clear * - hlo hhi hs64;omega) hcnt
  have rc:=ujy.cut_card cut rt
  left;clear * - rc hlo hhi;omega
 let Q_low:=hW0+C (α ^ 2 * η ckEff)*hR0+C (η umz.coh32 + γ1)*hV0
 have hQlow_deg:Q_low.natDegree<=16:=by
  have t1:(C (α ^ 2 * η ckEff)*hR0).natDegree<=16:=(natDegree_C_mul_le _ _).trans dR0
  have t2:(C (η umz.coh32 + γ1)*hV0).natDegree<=16:=(natDegree_C_mul_le _ _).trans dV0.le
  unfold Q_low;exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) t1)) t2)
 have hW_tilde_id (κ_d:L) :
  A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
   C (η umz.coh32 + γ1 + κ_d)*((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C 0*A.e ^ 2=
  A.e ^ 2*(Q_D+Q_low-C κ_d*(hV0+A0))+(B0 ^ 2+C (γ1 + κ_d)*B0*A.e):=by
  unfold Q_D Q_low;rw [hp2_eq,add_pow_char _ _ 2,mul_pow,map_zero,map_add,map_add,map_add,map_pow]
  linear_combination (norm:=(ring_nf;try simp only [show (2:L[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
 have hQD_pow2_of_VA0 (hVA0:(hV0+A0).natDegree=0) (k:ℕ) (hk0:0 < k) (hnp : ∀ j,k ≠ 2 ^ j) :
  Q_D.coeff k=0:=by
  have hA_eq (m:ℕ) (hm:0 < m):A0.coeff m=hV0.coeff m:=by
   have hz:(hV0+A0).coeff m=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   rw [coeff_add] at hz
   linear_combination (norm:=(ring_nf;try simp only [show (2:L)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hz
  have hA2:(A0 ^ 2).coeff k=0:=by
   rcases Nat.even_or_odd k with ⟨m,rfl⟩ | ⟨m,rfl⟩
   ·rw [<- two_mul,coeff_sq_even,hA_eq m (by omega)]
    dsimp only [hV0];rw [linear_coeff_not_pow2_g5 η umz.coV32 m (fun j => fun heq => hnp (j+1) (by rw [pow_succ',<- heq];omega)),zero_pow (by decide)]
   ·exact coeff_sq_odd A0 m
  have hAk:A0.coeff k=0:=by rw [hA_eq k hk0];dsimp only [hV0];exact linear_coeff_not_pow2_g5 η umz.coV32 k hnp
  unfold Q_D hT hN hR0
  simp only [coeff_add,coeff_C_mul,hA2,hAk,linear_coeff_not_pow2_g5 η _ k hnp,mul_zero,add_zero]
 by_cases h16_32:16 < Q_D.natDegree
 ·have hVA_ne0:(hV0+A0).natDegree ≠ 0:=by
   intro hVA0
   have hnp : ∀ j,Q_D.natDegree ≠ 2 ^ j:=fun j => by
    rcases (show j<=4\/5<=j by omega) with hj | hj
    ·have:2 ^ j<=16:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    ·have:32<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   have hnz:Q_D.coeff Q_D.natDegree ≠ 0:=leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at h16_32;omega)
   exact hnz (hQD_pow2_of_VA0 hVA0 Q_D.natDegree (by omega) hnp)
  have dW_t:(Q_D+Q_low-C 0*(hV0+A0)).natDegree=Q_D.natDegree:=by
   rw [map_zero,zero_mul,sub_zero,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  have dW_full:(A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
   C (η umz.coh32 + γ1+0)*((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C 0*A.e ^ 2).natDegree=
   2*A.e.natDegree+Q_D.natDegree:=by
   rw [hW_tilde_id 0]
   have hnz:Q_D+Q_low-C 0*(hV0+A0) ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dW_t;omega
   have h1:(A.e ^ 2*(Q_D+Q_low-C 0*(hV0+A0))).natDegree=2*A.e.natDegree+Q_D.natDegree:=by
    rw [natDegree_mul (pow_ne_zero 2 raw.en) hnz,natDegree_pow,dW_t]
   rw [natDegree_add_eq_left_of_natDegree_lt ((hBtail _).trans_le (by omega)),h1]
  have ind:=uvA.uAz7_s64_W η α β (η umz.coh32 + γ1+0) γT 0 raw.en hp
   (by omega) (by omega) (by omega) (by omega) (by omega) (hV_deg_of hVA_ne0) dW_full
  left;exact uvA.uBCD76_34_128 raw rt hd ind
 by_cases h16:Q_D.natDegree=16
 ·have hQnz:Q_D ≠ 0:=by intro hz;rw [hz,natDegree_zero] at h16;omega
  have vg:=s64_gU_axis η raw α β hα hp c' p1_s ph_s hdiff_s (d:=16) (by decide) ((hD_deg_of_QD hQnz).trans (by omega))
  have hcnt:(4*c' + 1*0+3*c' + 2047+1)*23 < (4+1)*(1+1)*(3+1)*(2047+1):=by
   clear * - hc';omega
  have cut:Cut A ((4*16384+A.U.natDegree+3*(2*A.U.natDegree-14336)+2047) / 23):=
   grid u' v vg 4 1 3 2047 23 _ (by decide) (by rw [raw.len];decide)
    (by simpa using inj3 4 3 2048 (by decide) (by decide))
    (by clear * - hlo hhi hs64;omega) hcnt
  have rc:=ujy.cut_card cut rt
  left;clear * - rc hlo hhi;omega
 have hA0_hi0 (hQD16:Q_D.natDegree < 16) (m:ℕ) (hm1:9<=m) (hm2:m<=15):A0.coeff m=0:=by
  have h0:Q_D.coeff (2*m)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hnp : ∀ j,2*m ≠ 2 ^ j:=fun j => by
   rcases (show j<=4\/5<=j by omega) with hj | hj
   ·have:2 ^ j<=16:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   ·have:32<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
  have hA2m:A0.coeff (2*m)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  unfold Q_D hT hN hR0 at h0
  simp only [coeff_add,coeff_C_mul,coeff_sq_even,hA2m,linear_coeff_not_pow2_g5 η _ (2*m) hnp,
   mul_zero,add_zero] at h0
  exact eq_zero_of_pow_eq_zero h0
 by_cases h8_16:8 < Q_D.natDegree
 ·have hQD16:Q_D.natDegree < 16:=by omega
  have hVA_ne0:(hV0+A0).natDegree ≠ 0:=by
   intro hVA0
   have hnp : ∀ j,Q_D.natDegree ≠ 2 ^ j:=fun j => by
    rcases (show j<=3\/4<=j by omega) with hj | hj
    ·have:2 ^ j<=8:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    ·have:16<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   have hnz:Q_D.coeff Q_D.natDegree ≠ 0:=leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at h8_16;omega)
   exact hnz (hQD_pow2_of_VA0 hVA0 Q_D.natDegree (by omega) hnp)
  have hQlow_mid (k:ℕ) (hk1:9<=k) (hk2:k<=15):Q_low.coeff k=0:=by
   have hnp : ∀ j,k ≠ 2 ^ j:=fun j => by
    rcases (show j<=3\/4<=j by omega) with hj | hj
    ·have:2 ^ j<=8:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    ·have:16<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   unfold Q_low hW0 hR0 hV0;simp only [coeff_add,coeff_C_mul,linear_coeff_not_pow2_g5 η _ k hnp,mul_zero,add_zero]
  have hVA_mid (k:ℕ) (hk1:9<=k) (hk2:k<=15):(hV0+A0).coeff k=0:=by
   have hnp : ∀ j,k ≠ 2 ^ j:=fun j => by
    rcases (show j<=3\/4<=j by omega) with hj | hj
    ·have:2 ^ j<=8:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    ·have:16<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   dsimp only [hV0];rw [coeff_add,linear_coeff_not_pow2_g5 η _ k hnp,hA0_hi0 hQD16 k hk1 hk2,add_zero]
  by_cases hVA16:(hV0+A0).natDegree=16
  ·have hVA16_nz:(hV0+A0).coeff 16 ≠ 0:=by
    rw [<- hVA16];exact leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at hVA16;omega)
   let κ_d:=(Q_D+Q_low).coeff 16 / (hV0+A0).coeff 16
   let Q_new:=Q_D+Q_low-C κ_d*(hV0+A0)
   have dQ_new:Q_new.natDegree=Q_D.natDegree:=by
    apply le_antisymm
    ·apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
     by_cases hk16:k=16
     ·subst hk16;unfold Q_new κ_d;rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hVA16_nz,sub_self]
     ·by_cases hgt:16 < k
      ·unfold Q_new;rw [coeff_sub,coeff_add,coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega),add_zero,mul_zero,sub_zero]
      ·unfold Q_new;rw [coeff_sub,coeff_add,coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt hk,hQlow_mid k (by omega) (by omega),
        hVA_mid k (by omega) (by omega),add_zero,mul_zero,sub_zero]
    ·apply le_natDegree_of_ne_zero
     unfold Q_new;rw [coeff_sub,coeff_add,coeff_C_mul,hQlow_mid Q_D.natDegree (by omega) (by omega),
      hVA_mid Q_D.natDegree (by omega) (by omega),add_zero,mul_zero,sub_zero]
     exact leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at h8_16;omega)
   have dW_full:(A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
    C (η umz.coh32 + γ1 + κ_d)*((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C 0*A.e ^ 2).natDegree=
    2*A.e.natDegree+Q_D.natDegree:=by
    rw [hW_tilde_id κ_d]
    have hnz:Q_new ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dQ_new;omega
    have h1:(A.e ^ 2*Q_new).natDegree=2*A.e.natDegree+Q_D.natDegree:=by
     rw [natDegree_mul (pow_ne_zero 2 raw.en) hnz,natDegree_pow,dQ_new]
    change (A.e ^ 2*Q_new+_).natDegree=_
    rw [natDegree_add_eq_left_of_natDegree_lt ((hBtail _).trans_le (by omega)),h1]
   have ind:=uvA.uAz7_s64_W η α β (η umz.coh32 + γ1 + κ_d) γT 0 raw.en hp
    (by omega) (by omega) (by omega) (by omega) (by omega) (hV_deg_of hVA_ne0) dW_full
   left;exact uvA.uBCD76_34_128 raw rt hd ind
  ·have hVA_le8:(hV0+A0).natDegree<=8:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
    by_cases hk16:k=16
    ·subst hk16;by_contra hc;exact hVA16 (le_antisymm hVA_le16 (le_natDegree_of_ne_zero hc))
    ·by_cases hgt:16 < k
     ·exact coeff_eq_zero_of_natDegree_lt (by omega)
     ·exact hVA_mid k (by omega) (by omega)
   by_cases hc16:(Q_D+Q_low).coeff 16 ≠ 0
   ·have dQ16:(Q_D+Q_low-C 0*(hV0+A0)).natDegree=16:=by
     rw [map_zero,zero_mul,sub_zero]
     exact le_antisymm ((natDegree_add_le _ _).trans (max_le (by omega) hQlow_deg)) (le_natDegree_of_ne_zero hc16)
    have dW_full:(A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
     C (η umz.coh32 + γ1+0)*((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C 0*A.e ^ 2).natDegree=
     2*A.e.natDegree+16:=by
     rw [hW_tilde_id 0]
     have hnz:Q_D+Q_low-C 0*(hV0+A0) ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dQ16;omega
     have h1:(A.e ^ 2*(Q_D+Q_low-C 0*(hV0+A0))).natDegree=2*A.e.natDegree+16:=by
      rw [natDegree_mul (pow_ne_zero 2 raw.en) hnz,natDegree_pow,dQ16]
     rw [natDegree_add_eq_left_of_natDegree_lt ((hBtail _).trans_le (by omega)),h1]
    have ind:=uvA.uAz7_s64_W η α β (η umz.coh32 + γ1+0) γT 0 raw.en hp
     (by omega) (by omega) (by decide) (by decide) (by omega) (hV_deg_of hVA_ne0) dW_full
    left;exact uvA.uBCD76_34_128 raw rt hd ind
   ·push Not at hc16
    have dQd:(Q_D+Q_low-C 0*(hV0+A0)).natDegree=Q_D.natDegree:=by
     rw [map_zero,zero_mul,sub_zero]
     apply le_antisymm
     ·apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
      by_cases hk16:k=16
      ·subst hk16;exact hc16
      ·by_cases hgt:16 < k
       ·rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),add_zero]
       ·rw [coeff_add,coeff_eq_zero_of_natDegree_lt hk,hQlow_mid k (by omega) (by omega),add_zero]
     ·apply le_natDegree_of_ne_zero
      rw [coeff_add,hQlow_mid Q_D.natDegree (by omega) (by omega),add_zero]
      exact leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at h8_16;omega)
    have dW_full:(A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
     C (η umz.coh32 + γ1+0)*((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C 0*A.e ^ 2).natDegree=
     2*A.e.natDegree+Q_D.natDegree:=by
     rw [hW_tilde_id 0]
     have hnz:Q_D+Q_low-C 0*(hV0+A0) ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dQd;omega
     have h1:(A.e ^ 2*(Q_D+Q_low-C 0*(hV0+A0))).natDegree=2*A.e.natDegree+Q_D.natDegree:=by
      rw [natDegree_mul (pow_ne_zero 2 raw.en) hnz,natDegree_pow,dQd]
     rw [natDegree_add_eq_left_of_natDegree_lt ((hBtail _).trans_le (by omega)),h1]
    have ind:=uvA.uAz7_s64_W η α β (η umz.coh32 + γ1+0) γT 0 raw.en hp
     (by omega) (by omega) (by omega) (by omega) (by omega) (hV_deg_of hVA_ne0) dW_full
    left;exact uvA.uBCD76_34_128 raw rt hd ind
 by_cases h8:Q_D.natDegree=8
 ·have hQnz:Q_D ≠ 0:=by intro hz;rw [hz,natDegree_zero] at h8;omega
  have vg:=s64_gU_axis η raw α β hα hp c' p1_s ph_s hdiff_s (d:=8) (by decide) ((hD_deg_of_QD hQnz).trans (by omega))
  by_cases h25:A.U.natDegree<=25000
  ·have hc25:c'<=147:=by unfold c' c;omega
   have hcnt:(8*c' + 1*0+7*c' + 1023+1)*45 < (8+1)*(1+1)*(7+1)*(1023+1):=by
    clear * - hc25;omega
   have cut:Cut A ((8*16384+A.U.natDegree+7*(2*A.U.natDegree-15360)+1023) / 45):=
    grid u' v vg 8 1 7 1023 45 _ (by decide) (by rw [raw.len];decide)
     (by simpa using inj3 8 7 1024 (by decide) (by decide))
     (by clear * - hlo hhi hs64;omega) hcnt
   have rc:=ujy.cut_card cut rt
   right;clear * - rc hlo h25;omega
  ·have hcnt:(11*c' + 1*0+7*c' + 1023+1)*41 < (11+1)*(1+1)*(7+1)*(1023+1):=by
    clear * - hc';omega
   have cut:Cut A ((11*16384+A.U.natDegree+7*(2*A.U.natDegree-15360)+1023) / 41):=
    grid u' v vg 11 1 7 1023 41 _ (by decide) (by rw [raw.len];decide)
     (by simpa using inj3 11 7 1024 (by decide) (by decide))
     (by clear * - hlo hhi hs64;omega) hcnt
   have rc:=ujy.cut_card cut rt
   right;clear * - rc h25 hhi;omega
 have hQD8:Q_D.natDegree < 8:=by omega
 have hQD_c32:A0.coeff 16 ^ 2 + γT * η (atIndex umz.coT32 5)=0:=by
  have h0:Q_D.coeff 32=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hA32:A0.coeff 32=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hN32:hN.coeff 32=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hR32:hR0.coeff 32=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  unfold Q_D at h0
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (32:ℕ)=2*16 by decide,coeff_sq_even,show 2*16=32 by decide,hA32,hN32,hR32,
   show (32:ℕ)=2 ^ 5 by decide,uek] at h0
  simpa only [mul_zero,add_zero] using h0
 have hQD_c16:A0.coeff 8 ^ 2 + γ1*A0.coeff 16 + γT * η (atIndex umz.coT32 4) +
  β ^ 2 * η (atIndex umz.coN32 4) + α ^ 2 * η ckEff * η (atIndex umz.coR032 4)=0:=by
  have h0:Q_D.coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  unfold Q_D at h0
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (16:ℕ)=2*8 by decide,coeff_sq_even,show 2*8=16 by decide,
   show (16:ℕ)=2 ^ 4 by decide,uek,uek,uek] at h0
  exact h0
 have hQD_c8:A0.coeff 4 ^ 2 + γ1*A0.coeff 8 + γT * η (atIndex umz.coT32 3) +
  β ^ 2 * η (atIndex umz.coN32 3) + α ^ 2 * η ckEff * η (atIndex umz.coR032 3)=0:=by
  have h0:Q_D.coeff 8=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  unfold Q_D at h0
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (8:ℕ)=2*4 by decide,coeff_sq_even,show 2*4=8 by decide,
   show (8:ℕ)=2 ^ 3 by decide,uek,uek,uek] at h0
  exact h0
 by_cases hVA0:(hV0+A0).natDegree=0
 ·have hA_eq (m:ℕ) (hm:0 < m):A0.coeff m=hV0.coeff m:=by
   have hz:(hV0+A0).coeff m=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   rw [coeff_add] at hz;linear_combination (norm:=(ring_nf;try simp only [show (2:L)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hz
  have ha16:A0.coeff 16=η (atIndex umz.coV32 4):=by rw [hA_eq 16 (by decide),show (16:ℕ)=2 ^ 4 by decide,uek]
  have ha8:A0.coeff 8=η (atIndex umz.coV32 3):=by rw [hA_eq 8 (by decide),show (8:ℕ)=2 ^ 3 by decide,uek]
  have ha4:A0.coeff 4=η (atIndex umz.coV32 2):=by rw [hA_eq 4 (by decide),show (4:ℕ)=2 ^ 2 by decide,uek]
  rw [ha16] at hQD_c32 hQD_c16;rw [ha8] at hQD_c16 hQD_c8;rw [ha4] at hQD_c8
  exact absurd (cert1_contra η α β hα hQD_c32 hQD_c16 hQD_c8) False.elim
 let v_deg:=(hV0+A0).natDegree
 have hv_pos:0 < v_deg:=by omega
 have hv_nz:(hV0+A0).coeff v_deg ≠ 0:=
  leadingCoeff_ne_zero.mpr (by intro hz;dsimp only [v_deg] at hv_pos;rw [hz,natDegree_zero] at hv_pos;omega)
 let Q_W1:=A0 ^ 2+C (η umz.coh32)*A0+hW0+C γT*hT+C (β ^ 2)*hN
 have hQW1_eq:Q_W1=Q_D+hW0+C (α ^ 2 * η ckEff)*hR0+C (η umz.coh32 + γ1)*A0:=by
  unfold Q_W1 Q_D;rw [map_add]
  linear_combination (norm:=(ring_nf;try simp only [show (2:L[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
 have hQW1_le16:Q_W1.natDegree<=16:=by
  rw [hQW1_eq]
  have t1:(C (α ^ 2 * η ckEff)*hR0).natDegree<=16:=(natDegree_C_mul_le _ _).trans dR0
  have t2:(C (η umz.coh32 + γ1)*A0).natDegree<=16:=(natDegree_C_mul_le _ _).trans hA0_deg
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) t1)) t2)
 let κ:=Q_W1.coeff v_deg / (hV0+A0).coeff v_deg
 let c0:=(Q_W1-C κ * (hV0+A0)).coeff 0
 let Q_A':=Q_W1-C κ * (hV0+A0)-C c0
 have hQA'_id :
  A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
   C κ * ((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C c0*A.e ^ 2=
  A.e ^ 2*Q_A' + (B0 ^ 2+C (η umz.coh32 + κ)*B0*A.e):=by
  unfold Q_A' Q_W1;rw [hp2_eq,add_pow_char _ _ 2,mul_pow,map_add,map_pow]
  linear_combination (norm:=(ring_nf;try simp only [show (2:L[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
 have hQA'_le16:Q_A'.natDegree<=16:=by
  unfold Q_A'
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
   (max_le hQW1_le16 ((natDegree_C_mul_le _ _).trans hVA_le16))) (by rw [natDegree_C];omega))
 have hQA'_c0:Q_A'.coeff 0=0:=by unfold Q_A' c0;rw [coeff_sub,coeff_C,if_pos rfl,sub_self]
 have hQA'_cv:Q_A'.coeff v_deg=0:=by
  unfold Q_A' κ;rw [coeff_sub,coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hv_nz,sub_self,coeff_C,
   if_neg (by omega),sub_zero]
 by_cases hQA'_nz:Q_A' ≠ 0
 ·have hw_pos:0 < Q_A'.natDegree:=by
   by_contra h0;have hd0:Q_A'.natDegree=0:=by omega
   have:=leadingCoeff_ne_zero.mpr hQA'_nz;rw [leadingCoeff,hd0] at this;exact this hQA'_c0
  have hvw:v_deg ≠ Q_A'.natDegree:=by
   intro heq;have:=leadingCoeff_ne_zero.mpr hQA'_nz;rw [leadingCoeff,<- heq] at this;exact this hQA'_cv
  have dW_full:(A.e ^ 2*(hW0+(C β) ^ 2*hN)+p2 ^ 2-C (η umz.coh32)*p2*A.e -
   C κ * ((A.e*hV0+p2)*A.e)-C γT*(hT*A.e ^ 2)-C c0*A.e ^ 2).natDegree=
   2*A.e.natDegree+Q_A'.natDegree:=by
   rw [hQA'_id]
   have h1:(A.e ^ 2*Q_A').natDegree=2*A.e.natDegree+Q_A'.natDegree:=by
    rw [natDegree_mul (pow_ne_zero 2 raw.en) hQA'_nz,natDegree_pow]
   rw [natDegree_add_eq_left_of_natDegree_lt ((hBtail _).trans_le (by omega)),h1]
  have ind:=uvA.uAz7_s64_W η α β κ γT c0 raw.en hp
   hv_pos (by omega) hw_pos (by omega) hvw (hV_deg_of hVA0) dW_full
  left;exact uvA.uBCD76_34_128 raw rt hd ind
 push Not at hQA'_nz
 have hA0_nonpow2 : ∀ k,k ≤ 16->k ≠ 0->k ≠ 1->k ≠ 2->k ≠ 4->k ≠ 8->k ≠ 16->A0.coeff k=0:=by
  intro k hk h0 h1 h2 h4 h8' h16'
  have hhi : ∀ m,9 ≤ m->m ≤ 15->A0.coeff m=0:=hA0_hi0 (by omega)
  have h567 : ∀ m,5 ≤ m->m ≤ 7->A0.coeff m=0:=by
   intro m hm1 hm2
   have h0' : Q_D.coeff (2*m)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have hnp : ∀ j,2*m ≠ 2 ^ j:=fun j => by
    rcases (show j<=3\/4<=j by omega) with hj | hj
    ·have:2 ^ j<=8:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    ·have:16<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
   have hA2m:A0.coeff (2*m)=0:=hhi (2*m) (by omega) (by omega)
   unfold Q_D hT hN hR0 at h0'
   simp only [coeff_add,coeff_C_mul,coeff_sq_even,hA2m,linear_coeff_not_pow2_g5 η _ (2*m) hnp,
    mul_zero,add_zero] at h0'
   exact eq_zero_of_pow_eq_zero h0'
  by_cases hge9:9<=k
  ·exact hhi k hge9 (by omega)
  ·by_cases hge5:5<=k
   ·exact h567 k hge5 (by omega)
   ·have hk3:k=3:=by omega
    subst hk3
    have h6:Q_A'.coeff 6=0:=by rw [hQA'_nz,coeff_zero]
    have hnp6 : ∀ j,(6:ℕ) ≠ 2 ^ j:=fun j => by
     rcases (show j<=2\/3<=j by omega) with hj | hj
     ·have:2 ^ j<=4:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
     ·have:8<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    have hA6:A0.coeff 6=0:=h567 6 (by decide) (by decide)
    unfold Q_A' Q_W1 hW0 hT hN hV0 at h6
    have hA2_6:(A0 ^ 2).coeff 6=(A0.coeff 3) ^ 2:=by rw [show (6:ℕ)=2*3 by decide,coeff_sq_even]
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_C,show (6:ℕ) ≠ 0 by decide,↓reduceIte,
     hA2_6,hA6,linear_coeff_not_pow2_g5 η _ 6 hnp6,mul_zero,add_zero,sub_zero] at h6
    exact eq_zero_of_pow_eq_zero h6
 obtain ⟨A_add,hA_add,dA_add,hA0_split⟩:=addPoly_of_coeffs A0 hA0_deg hA0_nonpow2
 let h_new:=h_s+A_add
 have hh_new:AddPoly h_new:=add_poly_add_g5 hh_s hA_add
 let p_new:=B0+C (A0.coeff 0)*A.e
 have ej_new:A.J=A.e*h_new+p_new:=by
  rw [ej_s,hp2_eq,hA0_split];unfold h_new p_new;ring
 have dp_new:p_new.natDegree<=A.e.natDegree:=
  (natDegree_add_le _ _).trans (max_le hB0_deg.le (natDegree_C_mul_le _ _))
 have dh_new:h_new.natDegree=16384:=by
  unfold h_new;rw [natDegree_add_eq_left_of_natDegree_lt (by omega),dh_s]
 have hnewn:h_new ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dh_new;omega
 let c'':=c-64
 have hc'' : c''=A.e.natDegree/\c''<=191:=by unfold c'';omega
 obtain ⟨p1_n,ph_n⟩:=u4e_shift_g5 raw hh_new ej_new c'' (by omega)
 let u'' : Axis A 1 0 c'' 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,p1_n⟩,⟨h_new,hnewn,dh_new,ph_n⟩⟩
 by_cases h22:22269<=A.U.natDegree
 ·have inj2 (m k:ℕ) (hk:k < 8192) :
   Function.Injective (fun z:Fin (m+1) × Fin 2 × Fin 1 × Fin (k+1) =>
    z.1.val*16384+z.2.1.val*8192+z.2.2.1.val*0+z.2.2.2.val):=by
   rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq;dsimp only at eq
   have:=i.isLt;have:=i'.isLt;have:=l.isLt;have:=l'.isLt
   have:=w.isLt;have:=w'.isLt;have:=x.isLt;have:=x'.isLt
   ext <;> dsimp only <;> omega
  by_cases h26:A.U.natDegree<=26111
  ·have hc26:c''<=139:=by unfold c'' c;omega
   have cut:Cut A ((5*16384+A.U.natDegree+55*c'') / 11):=
    grid u'' v (flat A) 5 1 0 (55*c'') 11 _ (by decide) (by rw [raw.len];decide)
     (by simpa using inj2 5 (55 * c'') (by clear * - hc26;omega))
     (by clear * - hs64;omega) (by clear * - hc26;omega)
   have rc:=ujy.cut_card cut rt
   right;clear * - rc h22 h26 hc'';unfold c'' c at rc;omega
  ·have cut:Cut A ((4*16384+A.U.natDegree+36*c'') / 9):=
    grid u'' v (flat A) 4 1 0 (36*c'') 9 _ (by decide) (by rw [raw.len];decide)
     (by simpa using inj2 4 (36 * c'') (by clear * - hc'';omega))
     (by clear * - hs64;omega) (by clear * - hc'';omega)
   have rc:=ujy.cut_card cut rt
   right;clear * - rc h26 hhi hc'';unfold c'' c at rc;omega
 have hY22:A.U.natDegree<=22268:=by omega
 by_cases hc4_nz:Q_D.coeff 4 ≠ 0
 ·have dQD4:Q_D.natDegree=4:=by
   apply le_antisymm _ (le_natDegree_of_ne_zero hc4_nz)
   apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk
   by_cases hge8:8<=k
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
   ·have hk567:k=5\/k=6\/k=7:=by omega
    have hnp : ∀ j,k ≠ 2 ^ j:=fun j => by
     rcases (show j<=2\/3<=j by omega) with hj | hj
     ·have:2 ^ j<=4:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
     ·have:8<=2 ^ j:=Nat.pow_le_pow_right (show 0 < 2 by decide) hj;omega
    have hAk:A0.coeff k=0:=hA0_nonpow2 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hA2k:(A0 ^ 2).coeff k=0:=by
     rcases hk567 with rfl | rfl | rfl
     ·exact coeff_sq_odd A0 2
     ·rw [show (6:ℕ)=2*3 by decide,coeff_sq_even,
       hA0_nonpow2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       zero_pow (by decide)]
     ·exact coeff_sq_odd A0 3
    unfold Q_D hT hN hR0
    simp only [coeff_add,coeff_C_mul,hA2k,hAk,linear_coeff_not_pow2_g5 η _ k hnp,mul_zero,add_zero]
  have hQnz:Q_D ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dQD4;omega
  have hdiff_new:(h_new-linear η high5).natDegree<=64:=by
   have heq:h_new-linear η high5=(h_s-linear η high5)+A_add:=by unfold h_new;ring
   rw [heq];exact (natDegree_add_le _ _).trans (max_le hdiff_s (by omega))
  have vg'':=s64_gU_axis η raw α β hα hp c'' p1_n ph_n hdiff_new (d:=4) (by decide) ((hD_deg_of_QD hQnz).trans (by omega))
  by_cases h215:A.U.natDegree<=21500
  ·have hc215:c''<=103:=by unfold c'' c;omega
   have hcnt:(9*c'' + 1*0+9*c'' + 511+1)*43 < (9+1)*(1+1)*(9+1)*(511+1):=by
    clear * - hc215;omega
   have cut:Cut A ((9*16384+A.U.natDegree+9*(2*A.U.natDegree-15872)+511) / 43):=
    grid u'' v vg'' 9 1 9 511 43 _ (by decide) (by rw [raw.len];decide)
     (by
      rintro ⟨i,l,j,x⟩ ⟨i',l',j',x'⟩ eq;dsimp only at eq
      have hl:=l.isLt;have hl':=l'.isLt;have hj:=j.isLt;have hj':=j'.isLt
      have hx:=x.isLt;have hx':=x'.isLt
      have hbx:j.val*512+x.val < 8192:=by omega
      have hbx' : j'.val*512+x'.val < 8192:=by omega
      ext <;> dsimp only <;> omega)
     (by clear * - hlo hY22 hs64;omega) hcnt
   have rc:=ujy.cut_card cut rt
   right;clear * - rc hlo h215;omega
  ·have hc222:c''<=109:=by unfold c'' c;omega
   have hcnt:(21*c'' + 1*0+15*c'' + 511+1)*81 < (21+1)*(1+1)*(15+1)*(511+1):=by
    clear * - hc222;omega
   have cut:Cut A ((21*16384+A.U.natDegree+15*(2*A.U.natDegree-15872)+511) / 81):=
    grid u'' v vg'' 21 1 15 511 81 _ (by decide) (by rw [raw.len];decide)
     (by simpa using inj3 21 15 512 (by decide) (by decide))
     (by clear * - hlo hY22 hs64;omega) hcnt
   have rc:=ujy.cut_card cut rt
   right;clear * - rc h215 hY22;omega
 push Not at hc4_nz
 have hQD_c4:A0.coeff 2 ^ 2 + γ1*A0.coeff 4 + γT * η (atIndex umz.coT32 2) +
  β ^ 2 * η (atIndex umz.coN32 2) + α ^ 2 * η ckEff * η (atIndex umz.coR032 2)=0:=by
  have h0:=hc4_nz
  unfold Q_D at h0
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (4:ℕ)=2*2 by decide,coeff_sq_even,show 2*2=4 by decide,
   show (4:ℕ)=2 ^ 2 by decide,uek,uek,uek] at h0
  exact h0
 have hQA_c (k:ℕ) (hk:0 < k):Q_W1.coeff k=κ * ((hV0+A0).coeff k):=by
  have h0:Q_A'.coeff k=0:=by rw [hQA'_nz,coeff_zero]
  unfold Q_A' at h0;rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C,if_neg (by omega),sub_zero] at h0
  exact sub_eq_zero.mp h0
 have h2L:(2:L)=0:=CharTwo.two_eq_zero
 have hw16:(η umz.coh32 + γ1)*A0.coeff 16 + α ^ 2 * η ckEff * η (atIndex umz.coR032 4)=
  κ * (η (atIndex umz.coV32 4)+A0.coeff 16):=by
  have h:=hQA_c 16 (by decide)
  rw [hQW1_eq] at h
  have hQ16:Q_D.coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have hW16:hW0.coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_add,coeff_C_mul,hQ16,hW16,zero_add] at h;dsimp only [hR0,hV0] at h;rw [show (16:ℕ)=2 ^ 4 by decide,uek,uek] at h
  linear_combination h
 have hw8 : η (atIndex umz.coW32 3)+(η umz.coh32 + γ1)*A0.coeff 8 +
  α ^ 2 * η ckEff * η (atIndex umz.coR032 3)=κ * (η (atIndex umz.coV32 3)+A0.coeff 8):=by
  have h:=hQA_c 8 (by decide)
  rw [hQW1_eq] at h
  have hQ8:Q_D.coeff 8=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_add,coeff_C_mul,hQ8,zero_add] at h;dsimp only [hW0,hR0,hV0] at h;rw [show (8:ℕ)=2 ^ 3 by decide,uek,uek,uek] at h
  linear_combination h
 have hw4 : η (atIndex umz.coW32 2)+(η umz.coh32 + γ1)*A0.coeff 4 +
  α ^ 2 * η ckEff * η (atIndex umz.coR032 2)=κ * (η (atIndex umz.coV32 2)+A0.coeff 4):=by
  have h:=hQA_c 4 (by decide)
  rw [hQW1_eq] at h
  simp only [coeff_add,coeff_C_mul,hc4_nz,zero_add] at h;dsimp only [hW0,hR0,hV0] at h;rw [show (4:ℕ)=2 ^ 2 by decide,uek,uek,uek] at h
  linear_combination h
 have hw2:A0.coeff 1 ^ 2 + η umz.coh32*A0.coeff 2 + η (atIndex umz.coW32 1) +
  γT * η (atIndex umz.coT32 1) + β ^ 2 * η (atIndex umz.coN32 1)=
  κ * (η (atIndex umz.coV32 1)+A0.coeff 2):=by
  have h:=hQA_c 2 (by decide)
  unfold Q_W1 at h
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (2:ℕ)=2*1 by decide,coeff_sq_even,show 2*1=2 by decide,
   show (2:ℕ)=2 ^ 1 by decide,uek,uek,uek,uek] at h
  exact h
 have hw1 : η umz.coh32*A0.coeff 1 + η (atIndex umz.coW32 0) +
  γT * η (atIndex umz.coT32 0) + β ^ 2 * η (atIndex umz.coN32 0)=
  κ * (η (atIndex umz.coV32 0)+A0.coeff 1):=by
  have h:=hQA_c 1 (by decide)
  unfold Q_W1 at h
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   show (1:ℕ)=2*0+1 by decide,coeff_sq_odd,zero_add,show 2*0+1=1 by decide,
   show (1:ℕ)=2 ^ 0 by decide,uek,uek,uek,uek] at h
  exact h
 exact absurd (cert4_contra η α β κ (A0.coeff 16) (A0.coeff 8) (A0.coeff 4) (A0.coeff 2) (A0.coeff 1) hα
  hQD_c32 hQD_c16 hQD_c8 hQD_c4 hw16 hw8 hw4 hw2 hw1) False.elim
theorem Frame.uBPV75_32_g5_sharp {S:Source K} {p:K[X]}
 (f:Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
 ∃ M:ℕ,Witness S M/\
  (S.U.natDegree<=16384\/32768<=S.U.natDegree\/128*S.e.natDegree+32768<=S.U.natDegree\/
   704*M<=2097152+203*S.U.natDegree\/
   (S.U.natDegree=128*S.e.natDegree+1024/\46*M<=115711+15*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+8192/\100*M<=45*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+16384/\
    (M<=S.U.natDegree-15616\/24*M+2049<=11*S.U.natDegree\/
     64*M+26625<=30*S.U.natDegree\/61*M+63489<=30*S.U.natDegree\/
     11*M<=81919+S.U.natDegree))\/
   (S.U.natDegree=128*S.e.natDegree+24576/\
    ((S.U.natDegree<=29183/\9*M<=73727+S.U.natDegree)\/
     (29184<=S.U.natDegree/\7*M<=57343+S.U.natDegree)))):=by
 let η:=(jK).comp emb
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have cop:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
  rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
 let pL:=p.map jK
 have raw:Frame A 128 16384 (linear η high5) (linear η low5) pL:=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,cop,cr,add_linear _ _,add_linear _ _,
   ?_,?_,?_,?_⟩
  ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D_g5]
  ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D_g5]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128 / 2) (128*pL.natDegree)
   rw [natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x => A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne;obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have top:=raw.top
 have hd:(linear η high5).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have hdl:(linear η low5).natDegree=64:=udv η low5 6 unQ.1 unQ.2
 refine ⟨R.card,?_,?_⟩
 ·let Q:=∏ a ∈ R,(Polynomial.X-C a)
  have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
  refine ⟨1,by decide,Q,qn,by clear * - qd;omega,?_⟩
  intro x hx hu
  have mem:x ∈ R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X-C a) mem)
 ·by_cases out:S.U.natDegree<=16384\/32768<=S.U.natDegree\/128*S.e.natDegree+32768<=S.U.natDegree
  ·rcases out with h | h | h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl h)
   ·exact Or.inr (Or.inr (Or.inl h))
  push Not at out
  have hlo:16384 < A.U.natDegree:=by omega
  have hhi:A.U.natDegree < 32768:=by omega
  have hgap:A.U.natDegree < 128*A.e.natDegree+32768:=by omega
  let c:=A.U.natDegree / 128
  have hc:128<=c/\c<=255:=by unfold c;omega
  have finish_bcd (h:704*R.card<=2097152+203*A.U.natDegree) :
   S.U.natDegree<=16384\/32768<=S.U.natDegree\/128*S.e.natDegree+32768<=S.U.natDegree\/
   704*R.card<=2097152+203*S.U.natDegree\/
   (S.U.natDegree=128*S.e.natDegree+1024/\46*R.card<=115711+15*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+8192/\100*R.card<=45*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+16384/\
    (R.card<=S.U.natDegree-15616\/24*R.card+2049<=11*S.U.natDegree\/
     64*R.card+26625<=30*S.U.natDegree\/61*R.card+63489<=30*S.U.natDegree\/
     11*R.card<=81919+S.U.natDegree))\/
   (S.U.natDegree=128*S.e.natDegree+24576/\
    ((S.U.natDegree<=29183/\9*R.card<=73727+S.U.natDegree)\/
     (29184<=S.U.natDegree/\7*R.card<=57343+S.U.natDegree))):=
   Or.inr (Or.inr (Or.inr (Or.inl (by rw [<- nd];exact h))))
  have finish_3x4 (ind:uvA.Independent34_128 A.e (A.e*linear η high5+pL) (linear η low5)):=
   finish_bcd (uvA.uBCD76_34_128 raw rt hd ind)
  by_cases ple:pL.natDegree<=A.e.natDegree
  ·exact finish_3x4 (umz.uAz7_76_34_128 η raw.en (by omega) (by omega) (by omega) (by omega))
  let s:=pL.natDegree-A.e.natDegree
  have hs:1<=s/\s<=255/\pL.natDegree=A.e.natDegree+s/\A.U.natDegree=128*A.e.natDegree+128*s:=by
   unfold s;omega
  by_cases hs32:s < 32
  ·by_cases h4:s=4
   ·exact finish_3x4 (umz.uAuI76_34_128 η raw.en (by omega) (by omega))
   by_cases h8:s=8
   ·obtain ⟨u,v⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
    have hcnt:(7 * c+15 * 0+1023+1) * 46 < (7+1) * (15+1) * (1023+1):=by clear * - hc;omega
    have cut:=rect128_g5 u v 7 15 1023 46 ((115711+15*A.U.natDegree) / 46) 4 1
     rfl (by omega) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
     (by clear * - hlo hhi hs h8;omega) hcnt
    have rc:=ujy.cut_card cut rt
    right;right;right;right;left;exact ⟨by omega,by clear * - rc nd;omega⟩
   by_cases h16:s=16
   ·obtain ⟨u,v⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
    have hcnt:(3 * c+7 * 0+2047+1) * 23 < (3+1) * (7+1) * (2047+1):=by clear * - hc;omega
    have cut:=rect128_g5 u v 3 7 2047 23 ((51199+7*A.U.natDegree) / 23) 3 1
     rfl (by omega) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
     (by clear * - hlo hhi hs h16;omega) hcnt
    have rc:=ujy.cut_card cut rt
    exact finish_bcd (by clear * - rc hlo hhi;omega)
   ·exact finish_3x4 (umz.uAz7_76_34_128 η raw.en (by omega) (by omega) (by omega) (by omega))
  by_cases h16 : ¬ 16 ∣ s
  ·exact finish_3x4 (uvA.uAz7_hi_34_128 η raw.en hs.2.2.1 (by omega) h16)
  push Not at h16
  obtain ⟨k0,hk0⟩:=h16
  by_cases hodd:Odd k0
  ·obtain ⟨u,v⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
   have hcnt:(3 * c+7 * 0+2047+1) * 23 < (3+1) * (7+1) * (2047+1):=by clear * - hc;omega
   have cut:=rect128_g5 u v 3 7 2047 23 ((51199+7*A.U.natDegree) / 23) 3 k0
    rfl (by omega) hodd (by decide) (by decide) (by rw [raw.len];decide)
    (by clear * - hlo hhi hs;omega) hcnt
   have rc:=ujy.cut_card cut rt
   exact finish_bcd (by clear * - rc hlo hhi;omega)
  by_cases hm4:k0 % 4=2
  ·obtain ⟨u,v⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
   have hcnt:(4 * c+3 * 0+4095+1) * 16 < (4+1) * (3+1) * (4095+1):=by clear * - hc;omega
   have cut:=rect128_g5 u v 4 3 4095 16 ((69631+3*A.U.natDegree) / 16) 2 (k0 / 2)
    rfl (by omega) ⟨k0 / 4,by omega⟩ (by decide) (by decide) (by rw [raw.len];decide)
    (by clear * - hlo hhi hs;omega) hcnt
   have rc:=ujy.cut_card cut rt
   exact finish_bcd (by clear * - rc hlo hhi;omega)
  have hcase3:s=64\/s=128\/s=192:=by
   have:k0 % 2=0:=by by_contra h;exact hodd ⟨k0 / 2,by omega⟩
   omega
  rcases hcase3 with hs64 | hs128 | hs192
  · -- s = 64!
    let L5:=linear η low5
    have hL5d:L5.natDegree=64:=hdl
    have l5n:L5 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hL5d;omega
    let α:=pL.leadingCoeff / (L5.leadingCoeff*A.e.leadingCoeff)
    have hα : α ≠ 0:=div_ne_zero (leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at hs;omega))
     (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en))
    let p1:=pL-C α * L5*A.e
    have hp1:pL=C α * L5*A.e+p1:=by unfold p1;ring
    have dp1_lt:p1.natDegree < A.e.natDegree+64:=by
     have dmul:(C α * L5*A.e).natDegree<=A.e.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
     have dle:p1.natDegree<=A.e.natDegree+64:=(natDegree_sub_le _ _).trans (max_le (by omega) dmul)
     apply lt_of_le_of_ne dle;intro heq
     have hc0:p1.coeff (A.e.natDegree+64)=0:=by
      unfold p1
      rw [coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree+64=pL.natDegree by omega,
       coeff_natDegree,show pL.natDegree=(L5*A.e).natDegree by rw [natDegree_mul l5n raw.en];omega,
       coeff_natDegree,leadingCoeff_mul]
      unfold α;rw [div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en)),sub_self]
     rw [<- heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0;rw [hc0,natDegree_zero] at heq;omega
    by_cases hp1_32:A.e.natDegree+32 < p1.natDegree
    ·let s1:=p1.natDegree-A.e.natDegree
     have hs1:p1.natDegree=A.e.natDegree+s1/\32 < s1/\s1 < 64:=by unfold s1;omega
     by_cases h48:s1=48
     · -- s1 = 48: g_U (β = 0, D.deg = 2e + 96) with c1 = c - 16, m=4, n=1, w=1, k=4095, r=15 -> uBCD!
       let h1:=linear η high5+C α * L5
       have hh1:AddPoly h1:=add_poly_add_g5 raw.high (add_poly_scale_g5 α raw.low)
       have ej1:A.J=A.e*h1+p1:=by rw [raw.ej,hp1];unfold h1;ring
       have dh1:h1.natDegree=16384:=by
        have l:(C α * L5).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
        unfold h1;exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
       have h1n:h1 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dh1;omega
       have hdiff1:(h1-linear η high5).natDegree<=64:=by
        have heq:h1-linear η high5=C α * L5:=by unfold h1;ring
        rw [heq];exact (natDegree_C_mul_le _ _).trans hdl.le
       let c1:=c-16
       have hc1:c1<=239:=by unfold c1;omega
       obtain ⟨p1_1,ph_1⟩:=u4e_shift_g5 raw hh1 ej1 c1 (by unfold c1 c;omega)
       let u1:Axis A 1 0 c1 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,p1_1⟩,⟨h1,h1n,dh1,ph_1⟩⟩
       obtain ⟨_,v⟩:=axes_128_g5 raw hd 64 c (by omega) (by decide) (by unfold c;omega)
       have hp1_b0:pL=C α * L5*A.e+C 0*linear η umz.coT32*A.e+p1:=by simp [hp1]
       have hD96:(p1 ^ 2+C (α * (η hStar+(0 / α) ^ 2 * η umz.con32))*p1*A.e +
        (C (α ^ 2*(η c1Const+(0 / α) * η hStar+(0 / α) ^ 2 * η umz.com32+(0 / α) ^ 3 * η umz.con32)) *
         linear η umz.coT32+C ((0:L) ^ 2)*linear η umz.coN32 +
         C (α ^ 2 * η ckEff)*linear η umz.coR032)*A.e ^ 2).natDegree=2*A.e.natDegree+96:=by
        have d1:(p1 ^ 2).natDegree=2*A.e.natDegree+96:=by rw [natDegree_pow];omega
        have d2:(C (α * (η hStar+(0 / α) ^ 2 * η umz.con32))*p1*A.e).natDegree<=2*A.e.natDegree+48:=
         natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
        have d3:((C (α ^ 2*(η c1Const+(0 / α) * η hStar+(0 / α) ^ 2 * η umz.com32+(0 / α) ^ 3 * η umz.con32)) *
         linear η umz.coT32+C ((0:L) ^ 2)*linear η umz.coN32 +
         C (α ^ 2 * η ckEff)*linear η umz.coR032)*A.e ^ 2).natDegree<=2*A.e.natDegree+32:=by
         have dt0:(linear η umz.coT32).natDegree=32:=udv η umz.coT32 5 (by decide) (by decide +kernel)
         have dn0:(linear η umz.coN32).natDegree<=16:=ujC η umz.coN32 4 (by decide)
         have dr0:(linear η umz.coR032).natDegree<=16:=ujC η umz.coR032 4 (by decide)
         have dm:(C (α ^ 2*(η c1Const+(0 / α) * η hStar+(0 / α) ^ 2 * η umz.com32+(0 / α) ^ 3 * η umz.con32)) *
          linear η umz.coT32+C ((0:L) ^ 2)*linear η umz.coN32 +
          C (α ^ 2 * η ckEff)*linear η umz.coR032).natDegree<=32:=
          (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
           ((natDegree_C_mul_le _ _).trans dt0.le) ((natDegree_C_mul_le _ _).trans (by omega))))
           ((natDegree_C_mul_le _ _).trans (by omega)))
         exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_add_eq_left_of_natDegree_lt (by omega),d1];omega),
         natDegree_add_eq_left_of_natDegree_lt (by omega),d1]
       have vg:=s64_gU_axis η raw α 0 hα hp1_b0 c1 p1_1 ph_1 hdiff1 (d:=96) (by decide) hD96
       have hcnt:(4*c1+1*0+1*c1+4095+1)*15 < (4+1)*(1+1)*(1+1)*(4095+1):=by
        clear * - hc1;omega
       have cut:Cut A ((4*16384+A.U.natDegree+(2*A.U.natDegree-4096)+4095) / 15):=
        grid u1 v vg 4 1 1 4095 15 _ (by decide) (by rw [raw.len];decide)
         (by
          rintro ⟨i,l,j,x⟩ ⟨i',l',j',x'⟩ eq;dsimp only at eq
          have hl:=l.isLt;have hl':=l'.isLt;have hj:=j.isLt;have hj':=j'.isLt
          have hx:=x.isLt;have hx':=x'.isLt
          have ex:=congrArg (· % 4096) eq;simp only [show (16384:ℕ)=4*4096 by decide,
           show (8192:ℕ)=2*4096 by decide,show (128*96:ℕ)=3*4096 by decide] at ex eq
          have hx_eq:x.val=x'.val:=by omega
          have hj_eq:j.val=j'.val:=by omega
          ext <;> dsimp only <;> omega)
         (by
          clear * - hlo hhi hs hs64
          have heq:4*(0+16384)+1*(128*A.e.natDegree+128*64) +
           1*(256*A.e.natDegree+128*96)+4095=
           4*16384+A.U.natDegree+(2*A.U.natDegree-4096)+4095:=by omega
          rw [heq];omega) hcnt
       have rc:=ujy.cut_card cut rt
       exact finish_bcd (by clear * - rc hlo hhi;omega)
     ·have hn16 : ¬ 16 ∣ s1:=by rintro ⟨q,hq⟩;omega
      have hp1_b0:pL=C α * L5*A.e+C 0*linear η umz.coT32*A.e+p1:=by simp [hp1]
      exact finish_3x4 (uvA.uAz7_64_34_128 η α 0 raw.en hp1_b0 hs1.1 (.inl ⟨hs1.2.1,hs1.2.2,hn16⟩))
    · -- p1.natDegree ≤ A.e.natDegree + 32: subtract C β * T * e!
      let T5:=linear η umz.coT32
      have dT5:T5.natDegree=32:=udv η umz.coT32 5 (by decide) (by decide +kernel)
      have t5n:T5 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dT5;omega
      let β:=if p1.natDegree=A.e.natDegree+32 then p1.leadingCoeff / (T5.leadingCoeff*A.e.leadingCoeff) else 0
      let p2:=p1-C β * T5*A.e
      have hp2:pL=C α * L5*A.e+C β * T5*A.e+p2:=by rw [hp1];unfold p2;ring
      have dp2_lt:p2.natDegree < A.e.natDegree+32:=by
       by_cases heq32:p1.natDegree=A.e.natDegree+32
       ·have hβ_eq : β=p1.leadingCoeff / (T5.leadingCoeff*A.e.leadingCoeff):=if_pos heq32
        have dmul:(C β * T5*A.e).natDegree<=A.e.natDegree+32:=
         natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
        have dle:p2.natDegree<=A.e.natDegree+32:=(natDegree_sub_le _ _).trans (max_le (by omega) dmul)
        apply lt_of_le_of_ne dle;intro heq
        have hc0:p2.coeff (A.e.natDegree+32)=0:=by
         unfold p2;rw [coeff_sub,mul_assoc,coeff_C_mul,<- heq32,coeff_natDegree,
          show p1.natDegree=(T5*A.e).natDegree by rw [natDegree_mul t5n raw.en];omega,
          coeff_natDegree,leadingCoeff_mul,hβ_eq,
          div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr t5n) (leadingCoeff_ne_zero.mpr raw.en)),sub_self]
        rw [<- heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0;rw [hc0,natDegree_zero] at heq;omega
       ·have hβ0 : β=0:=if_neg heq32
        unfold p2;rw [hβ0,map_zero,zero_mul,zero_mul,sub_zero];omega
      by_cases hp2_16:A.e.natDegree+16 < p2.natDegree
      ·let s2:=p2.natDegree-A.e.natDegree
       have hs2:p2.natDegree=A.e.natDegree+s2/\16 < s2/\s2 < 32:=by unfold s2;omega
       exact finish_3x4 (uvA.uAz7_64_34_128 η α β raw.en hp2 hs2.1 (.inr ⟨hs2.2.1,hs2.2.2⟩))
      ·rcases s64_close_D η raw rt hd hlo hhi (by omega) α β hα hp2 (by omega) with hbcd | h45
       ·exact finish_bcd hbcd
       ·right;right;right;right;right;left;exact ⟨by omega,by clear * - h45 nd;omega⟩
  · -- s = 128!
    have hepos:0 < A.e.natDegree:=by omega
    let T5:=linear η umz.coc32
    have hT5:=coc32_deg_g5 η
    have hT5d:T5.natDegree=128:=hT5.1
    have hT5n:T5 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hT5d;omega
    let α:=pL.leadingCoeff / A.e.leadingCoeff
    let Q:=pL-C α * T5*A.e
    have hpQ:pL=C α * T5*A.e+Q:=by unfold Q;ring
    have dQ_lt:Q.natDegree < A.e.natDegree+128:=by
     have dmul:(C α * T5*A.e).natDegree<=A.e.natDegree+128:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
     have dle:Q.natDegree<=A.e.natDegree+128:=(natDegree_sub_le _ _).trans (max_le (by omega) dmul)
     apply lt_of_le_of_ne dle;intro heq
     have hc0:Q.coeff (A.e.natDegree+128)=0:=by
      unfold Q
      rw [coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree+128=pL.natDegree by omega,
       coeff_natDegree,show pL.natDegree=(T5*A.e).natDegree by rw [natDegree_mul hT5n raw.en];omega,
       coeff_natDegree,leadingCoeff_mul,hT5.2,one_mul]
      unfold α;rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en),sub_self]
     rw [<- heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0;rw [hc0,natDegree_zero] at heq;omega
    have h128eq:S.U.natDegree=128*S.e.natDegree+16384:=by rw [<- nd,<- ne,hs.2.2.2,hs128]
    by_cases hQ6:Q.natDegree<=A.e.natDegree+6
    ·let G:=A.U+C (α ^ 128)*A.e ^ 127*A.J
     have hGn:G ≠ 0:=by
      intro hGz
      have hdvd:A.e ∣ A.U:=by
       refine ⟨C (α ^ 128)*A.e ^ 126*A.J,?_⟩
       have h0:A.U=-(C (α ^ 128)*A.e ^ 127*A.J):=eq_neg_of_add_eq_zero_left hGz
       rw [h0,CharTwo.neg_eq];ring
      have hdvd2:A.e ∣ A.e ^ A.ℓ:=dvd_pow_self A.e (by rw [raw.len];decide)
      have:=natDegree_eq_zero_of_isUnit (cr.isUnit_of_dvd' hdvd hdvd2);omega
     have hGev : ∀ x ∈ R,G.eval x=0:=by
      intro x hx;have:=rt x hx;unfold G;simp [eval_add,eval_mul,this.1,this.2.1]
     have hGdeg:G.natDegree<=A.U.natDegree-15616:=by
      have hsp:=high5_split_32_g5 η
      have hBdeg:(linear η high5-T5 ^ 128).natDegree<=64:=by
       rw [hsp]
       have d1:(linear η umz.coV32).natDegree<=16:=ujC η umz.coV32 4 (by decide)
       have d2:(C (η umz.coa32)*linear η low5).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
       have d3:(C (η umz.cob32)*linear η umz.coT32).natDegree<=32:=
        (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
       exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
      have hGeq:G=(linear η low5+C (α ^ 128)*(linear η high5-T5 ^ 128) +
       C (α ^ 128 * α)*T5)*A.e ^ 128+Q ^ 128+C (α ^ 128)*A.e ^ 127*Q:=by
       unfold G;rw [raw.eu,raw.len,raw.ej,hpQ]
       have hpow:(C α * T5*A.e+Q) ^ 128=C (α ^ 128)*T5 ^ 128*A.e ^ 128+Q ^ 128:=by
        rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow,<- map_pow]
       rw [hpow,map_mul]
       have hsub:linear η high5=(linear η high5-T5 ^ 128)+T5 ^ 128:=by ring
       rw [hsub];have h2:(2:L[X])=0:=CharTwo.two_eq_zero
       linear_combination C (α ^ 128)*T5 ^ 128*A.e ^ 128*h2
      rw [hGeq]
      have t1:((linear η low5+C (α ^ 128)*(linear η high5-T5 ^ 128) +
       C (α ^ 128 * α)*T5)*A.e ^ 128).natDegree<=128*A.e.natDegree+768:=by
       have d0:(linear η low5+C (α ^ 128)*(linear η high5-T5 ^ 128) +
        C (α ^ 128 * α)*T5).natDegree<=128:=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
         (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
         ((natDegree_C_mul_le _ _).trans (by omega)))
       exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
      have t2:(Q ^ 128).natDegree<=128*A.e.natDegree+768:=by rw [natDegree_pow];omega
      have t3:(C (α ^ 128)*A.e ^ 127*Q).natDegree<=128*A.e.natDegree+768:=
       natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])) le_rfl).trans (by omega))
      exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t3)).trans (by omega)
     have hRle:R.card<=G.natDegree:=by by_contra! hlt;exact hGn (ujy.vanish_on G R hlt hGev)
     right;right;right;right;right;right;left;exact ⟨h128eq,Or.inl (by omega)⟩
    let s':=Q.natDegree-A.e.natDegree
    have hs' : 7<=s'/\s'<=127/\Q.natDegree=A.e.natDegree+s':=by unfold s';omega
    by_cases h9b:64 < s'/\¬ 16 ∣ s'
    ·let p1:=pL-C α * Polynomial.X ^ 128*A.e
     have hp1_eq:p1=C α * (T5-Polynomial.X ^ 128)*A.e+Q:=by unfold p1;rw [hpQ];ring
     have dp1:p1.natDegree=A.e.natDegree+s':=by
      have l:(C α * (T5-Polynomial.X ^ 128)*A.e).natDegree<=A.e.natDegree+64:=
       natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (coc32_sub_X128_deg_g5 η)) le_rfl).trans (by omega))
      rw [hp1_eq,natDegree_add_eq_right_of_natDegree_lt (by omega),hs'.2.2]
     have hr_eq:A.e*linear η high5+pL=(A.e*linear η high5+p1)+C α * Polynomial.X ^ 128*A.e:=by
      unfold p1;ring
     have ind:=uvA.indep34_128_shift α (uvA.uAz7_hi_34_128 η raw.en dp1 (by omega) h9b.2)
     rw [<- hr_eq] at ind;exact finish_3x4 ind
    by_cases h9ef:(32 < s'/\s' < 64/\¬ 16 ∣ s')\/(8 < s'/\s' < 32/\¬ 4 ∣ s')\/s'=7
    ·exact finish_3x4 (uvA.uAz7_34_128_Q η α raw.en hpQ hs'.2.2 h9ef)
    let g:=C (α ^ 128)*(linear η high5*A.e ^ 128)+A.U
    have hg_deg:g.natDegree=128*A.e.natDegree+128*s':=by
     have hsp:=high5_split_32_g5 η
     have hBdeg:(linear η high5-T5 ^ 128).natDegree<=64:=by
      rw [hsp]
      have d1:(linear η umz.coV32).natDegree<=16:=ujC η umz.coV32 4 (by decide)
      have d2:(C (η umz.coa32)*linear η low5).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
      have d3:(C (η umz.cob32)*linear η umz.coT32).natDegree<=32:=
       (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
     have hgeq:g=(C (α ^ 128)*(linear η high5-T5 ^ 128)+linear η low5)*A.e ^ 128+Q ^ 128:=by
      unfold g;rw [raw.eu,raw.len,hpQ]
      have hpow:(C α * T5*A.e+Q) ^ 128=C (α ^ 128)*T5 ^ 128*A.e ^ 128+Q ^ 128:=by
       rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow,<- map_pow]
      rw [hpow]
      have hsub:linear η high5=(linear η high5-T5 ^ 128)+T5 ^ 128:=by ring
      rw [hsub];have h2:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α ^ 128)*T5 ^ 128*A.e ^ 128*h2
     rw [hgeq]
     have l1:((C (α ^ 128)*(linear η high5-T5 ^ 128)+linear η low5)*A.e ^ 128).natDegree<=
      128*A.e.natDegree+64:=by
      have ha0:(C (α ^ 128)*(linear η high5-T5 ^ 128)+linear η low5).natDegree<=64:=
       (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hBdeg) hdl.le)
      exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
     have l2:(Q ^ 128).natDegree=128*A.e.natDegree+128*s':=by rw [natDegree_pow,hs'.2.2];omega
     rw [natDegree_add_eq_right_of_natDegree_lt (by omega),l2]
    have hgn:g ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hg_deg;omega
    obtain ⟨p1_c,ph_c⟩:=raw.u4e hd (by decide) c (by unfold c;omega)
    obtain ⟨_,_,pu_c,pv_c⟩:=raw.pack le_rfl
    rw [raw.len] at pu_c pv_c
    have pg0:Packed A 1 128 c (A.e ^ 128):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pv_c
    have pg1:Packed A 1 128 c g:=by
     apply Packed.add
     ·apply Packed.scale;simpa only [mul_zero,add_zero,zero_add] using ph_c.mul pv_c
     ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pu_c
    let vg:Axis A 1 128 c (128*A.e.natDegree) (128*s'):=
     ⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0⟩,⟨g,hgn,hg_deg,pg1⟩⟩
    let uU:Axis A 0 128 0 (128*A.e.natDegree) 16384:=
     ⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pv_c⟩,⟨A.U,raw.un,by omega,pu_c⟩⟩
    have finish_s128 (hM:704*R.card<=2097152+203*A.U.natDegree\/
     R.card<=A.U.natDegree-15616\/24*R.card+2049<=11*A.U.natDegree\/
     64*R.card+26625<=30*A.U.natDegree\/61*R.card+63489<=30*A.U.natDegree\/
     11*R.card<=81919+A.U.natDegree) :
     S.U.natDegree<=16384\/32768<=S.U.natDegree\/128*S.e.natDegree+32768<=S.U.natDegree\/
     704*R.card<=2097152+203*S.U.natDegree\/
     (S.U.natDegree=128*S.e.natDegree+1024/\46*R.card<=115711+15*S.U.natDegree)\/
     (S.U.natDegree=128*S.e.natDegree+8192/\100*R.card<=45*S.U.natDegree)\/
     (S.U.natDegree=128*S.e.natDegree+16384/\
      (R.card<=S.U.natDegree-15616\/24*R.card+2049<=11*S.U.natDegree\/
       64*R.card+26625<=30*S.U.natDegree\/61*R.card+63489<=30*S.U.natDegree\/
       11*R.card<=81919+S.U.natDegree))\/
     (S.U.natDegree=128*S.e.natDegree+24576/\
      ((S.U.natDegree<=29183/\9*R.card<=73727+S.U.natDegree)\/
       (29184<=S.U.natDegree/\7*R.card<=57343+S.U.natDegree))):=by
     rcases hM with h1 | h2 | h3 | h4 | h5 | h6
     ·exact finish_bcd h1
     ·right;right;right;right;right;right;left;exact ⟨h128eq,Or.inl (by rw [<- nd];exact h2)⟩
     ·right;right;right;right;right;right;left;exact ⟨h128eq,Or.inr (Or.inl (by rw [<- nd];exact h3))⟩
     ·right;right;right;right;right;right;left;exact ⟨h128eq,Or.inr (Or.inr (Or.inl (by rw [<- nd];exact h4)))⟩
     ·right;right;right;right;right;right;left;exact ⟨h128eq,Or.inr (Or.inr (Or.inr (Or.inl (by rw [<- nd];exact h5))))⟩
     ·right;right;right;right;right;right;left;exact ⟨h128eq,Or.inr (Or.inr (Or.inr (Or.inr (by rw [<- nd];exact h6))))⟩
    let h':=linear η high5+C α * T5
    have hh' : AddPoly h':=add_poly_add_g5 raw.high (add_poly_scale_g5 α (add_linear _ _))
    have ej' : A.J=A.e*h' + Q:=by rw [raw.ej,hpQ];unfold h';ring
    have dh' : h'.natDegree=16384:=by
     have l:(C α * T5).natDegree<=128:=(natDegree_C_mul_le _ _).trans hT5.1.le
     unfold h';rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
    have h'n:h' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dh';omega
    let g':=C (α ^ 128)*(h' * A.e ^ 128)+A.U
    have hg'_deg:g'.natDegree=128*A.e.natDegree+128*s':=by
     have hge:g'=g+C (α ^ 128 * α)*T5*A.e ^ 128:=by unfold g' g h';rw [map_mul];ring
     have l2:(C (α ^ 128 * α)*T5*A.e ^ 128).natDegree<=128*A.e.natDegree+128:=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans hT5.1.le) (by rw [natDegree_pow])).trans (by omega))
     rw [hge,natDegree_add_eq_left_of_natDegree_lt (by omega),hg_deg]
    have hg'n:g' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hg'_deg;omega
    clear_value s'
    by_cases hs64' : s'=64
    ·by_cases h24:A.U.natDegree<=24191
     ·let c64:=c-64
      have hc64:c64<=124:=by unfold c64 c;omega
      obtain ⟨p1',ph'⟩:=u4e_shift_g5 raw hh' ej' c64 (by unfold c64 c;omega)
      let uh' : Axis A 1 0 c64 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,p1'⟩,⟨h',h'n,dh',ph'⟩⟩
      have pg0' : Packed A 1 128 c64 (A.e ^ 128):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
      have pg1' : Packed A 1 128 c64 g':=by
       apply Packed.add
       ·apply Packed.scale;simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv_c
       ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
      let vg' : Axis A 1 128 c64 (128*A.e.natDegree) (128*s'):=
       ⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hg'n,hg'_deg,pg1'⟩⟩
      have hcnt:(5 * c64+1 * c64+8191+1) * 11 < (5+1) * (1+1) * (8191+1):=by clear * - hc64;omega
      have cut:=rect128_g5 uh' vg' 5 1 8191 11 ((81919+A.U.natDegree) / 11) 1 1
       rfl (by clear * - hs64';omega) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * - hlo hhi hs hs128 hs64';omega) hcnt
      have rc:=ujy.cut_card cut rt
      exact finish_s128 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - rc;omega))))))
     ·obtain ⟨uh,_⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
      have hcnt:(3 * c+1 * c+8191+1) * 7 < (3+1) * (1+1) * (8191+1):=by clear * - hc;omega
      have cut:=rect128_g5 uh vg 3 1 8191 7 ((49151+A.U.natDegree) / 7) 1 1
       rfl (by clear * - hs64';omega) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * - hlo hhi hs hs128 hs64';omega) hcnt
      have rc:=ujy.cut_card cut rt
      exact finish_s128 (Or.inr (Or.inr (Or.inl (by clear * - rc h24 hhi;omega))))
    by_cases h32' : 32 ∣ s'
    ·obtain ⟨q32,hq32⟩:=h32'
     have hqodd:Odd q32:=⟨q32 / 2,by clear * - hq32 hs' hs64';omega⟩
     have hs'le:s'<=96:=by clear * - hq32 hs';omega
     have hcnt:(4 * 0+2 * c+4095+1) * 13 < (4+1) * (2+1) * (4095+1):=by clear * - hc;omega
     have cut:=rect128_g5 uU vg 4 2 4095 13 ((4*A.U.natDegree+2*(A.U.natDegree-16384+128*s')+4095) / 13) 2 q32
      rfl (by clear * - hq32;omega) hqodd (by decide) (by decide) (by rw [raw.len];decide)
      (by clear * - hlo hhi hs hs128 hs';omega) hcnt
     have rc:=ujy.cut_card cut rt
     exact finish_s128 (Or.inr (Or.inr (Or.inl (by clear * - rc hlo hhi hs'le;omega))))
    by_cases h16' : 16 ∣ s'
    ·obtain ⟨q16,hq16⟩:=h16'
     have hqodd:Odd q16:=by
      by_contra ho;have h2:q16 % 2=0:=by by_contra h;exact ho ⟨q16 / 2,by omega⟩
      exact h32' ⟨q16 / 2,by clear * - hq16 h2;omega⟩
     have hs'le:s'<=112:=by clear * - hq16 hs';omega
     have hcnt:(9 * 0+2 * c+2047+1) * 24 < (9+1) * (2+1) * (2047+1):=by clear * - hc;omega
     have cut:=rect128_g5 uU vg 9 2 2047 24 ((9*A.U.natDegree+2*(A.U.natDegree-16384+128*s')+2047) / 24) 3 q16
      rfl (by clear * - hq16;omega) hqodd (by decide) (by decide) (by rw [raw.len];decide)
      (by clear * - hlo hhi hs hs128 hs';omega) hcnt
     have rc:=ujy.cut_card cut rt
     exact finish_s128 (Or.inr (Or.inr (Or.inl (by clear * - rc hlo hhi hs'le;omega))))
    by_cases h8' : 8 ∣ s'
    ·obtain ⟨q8,hq8⟩:=h8'
     have hs'64:s' < 64:=by by_contra hge;exact h9b ⟨by omega,h16'⟩
     have hqodd:Odd q8:=by
      by_contra ho;have h2:q8 % 2=0:=by by_contra h;exact ho ⟨q8 / 2,by clear * - h;omega⟩
      exact h16' ⟨q8 / 2,by clear * - hq8 h2;omega⟩
     have hs'le:s'<=56:=by clear * - hq8 hs'64;omega
     have hcnt:(27 * 0+3 * c+1023+1) * 64 < (27+1) * (3+1) * (1023+1):=by clear * - hc;omega
     have cut:=rect128_g5 uU vg 27 3 1023 64 ((27*A.U.natDegree+3*(A.U.natDegree-16384+128*s')+1023) / 64) 4 q8
      rfl (by clear * - hq8;omega) hqodd (by decide) (by decide) (by rw [raw.len];decide)
      (by clear * - hlo hhi hs hs128 hs';omega) hcnt
     have rc:=ujy.cut_card cut rt
     exact finish_s128 (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - rc hlo hhi hs'le;omega)))))
    have hs'32:s' < 32/\4 ∣ s':=by
     have hlt64:s' < 64:=by by_contra hge;exact h9b ⟨by omega,h16'⟩
     have hlt32:s' < 32:=by by_contra hge;exact h9ef (.inl ⟨by omega,hlt64,h16'⟩)
     have hgt8:8 < s':=by by_contra hle;exact h9ef (.inr (.inr (by clear * - hle hs' h8';omega)))
     have h4:4 ∣ s':=by by_contra hn4;exact h9ef (.inr (.inl ⟨hgt8,hlt32,hn4⟩))
     exact ⟨hlt32,h4⟩
    obtain ⟨q4,hq4⟩:=hs'32.2
    have hs'le:s'<=28:=by clear * - hq4 hs'32;omega
    have hqodd:Odd q4:=by
     by_contra ho;have h2:q4 % 2=0:=by by_contra h;exact ho ⟨q4 / 2,by clear * - h;omega⟩
     exact h8' ⟨q4 / 2,by clear * - hq4 h2;omega⟩
    let c96:=c-96
    have hc96:c96<=159:=by unfold c96;omega
    obtain ⟨p1',ph'⟩:=u4e_shift_g5 raw hh' ej' c96 (by unfold c96 c;omega)
    have pg0' : Packed A 1 128 c96 (A.e ^ 128):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
    have pg1' : Packed A 1 128 c96 g':=by
     apply Packed.add
     ·apply Packed.scale;simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv_c
     ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
    let vg' : Axis A 1 128 c96 (128*A.e.natDegree) (128*s'):=
     ⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hg'n,hg'_deg,pg1'⟩⟩
    have hcnt:(25 * 0+5 * c96+511+1) * 61 < (25+1) * (5+1) * (511+1):=by clear * - hc96;omega
    have cut:=rect128_g5 uU vg' 25 5 511 61 ((25*A.U.natDegree+5*(A.U.natDegree-16384+128*s')+511) / 61) 5 q4
     rfl (by clear * - hq4;omega) hqodd (by decide) (by decide) (by rw [raw.len];decide)
     (by clear * - hlo hhi hs hs128 hs'32 hs';omega) hcnt
    have rc:=ujy.cut_card cut rt
    exact finish_s128 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - rc hlo hhi hs'le;omega))))))
  · -- s = 192!
    obtain ⟨u,v⟩:=axes_128_g5 raw hd s c hs.2.2.1 (by omega) (by unfold c;omega)
    have h192eq:S.U.natDegree=128*S.e.natDegree+24576:=by rw [<- nd,<- ne,hs.2.2.2,hs192]
    by_cases h29:A.U.natDegree<=29183
    ·have hc227:c<=227:=by unfold c;omega
     have hcnt:(4 * c+1 * 0+8191+1) * 9 < (4+1) * (1+1) * (8191+1):=by clear * - hc227;omega
     have cut:=rect128_g5 u v 4 1 8191 9 ((73727+A.U.natDegree) / 9) 1 3
      rfl (by clear * - hs192;omega) ⟨1,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
      (by clear * - hlo hhi hs hs192;omega) hcnt
     have rc:=ujy.cut_card cut rt
     right;right;right;right;right;right;right;exact ⟨h192eq,Or.inl ⟨by clear * - h29 nd;omega,by clear * - rc nd;omega⟩⟩
    ·have hcnt:(3 * c+1 * 0+8191+1) * 7 < (3+1) * (1+1) * (8191+1):=by clear * - hc;omega
     have cut:=rect128_g5 u v 3 1 8191 7 ((57343+A.U.natDegree) / 7) 1 3
      rfl (by clear * - hs192;omega) ⟨1,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
      (by clear * - hlo hhi hs hs192;omega) hcnt
     have rc:=ujy.cut_card cut rt
     right;right;right;right;right;right;right;exact ⟨h192eq,Or.inr ⟨by clear * - h29 nd;omega,by clear * - rc nd;omega⟩⟩
theorem Frame.uBPV75_32_g5 {S:Source K} {p:K[X]}
 (f:Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
 ∃ M:ℕ,Witness S M/\
  (S.U.natDegree<=16384\/32768<=S.U.natDegree\/128*S.e.natDegree+32768<=S.U.natDegree\/
   704*M<=2097152+203*S.U.natDegree\/
   (S.U.natDegree=128*S.e.natDegree+1024/\46*M<=115711+15*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+8192/\100*M<=45*S.U.natDegree)\/
   (S.U.natDegree=128*S.e.natDegree+16384/\
    (M<=S.U.natDegree-15616\/13*M<=6*S.U.natDegree\/11*M<=81919+S.U.natDegree))\/
   (S.U.natDegree=128*S.e.natDegree+24576/\
    (9*M<=73727+S.U.natDegree\/7*M<=57343+S.U.natDegree))):=by
 obtain ⟨M,wm,hb⟩:=Frame.uBPV75_32_g5_sharp f
 refine ⟨M,wm,?_⟩
 by_cases hhi:32768<=S.U.natDegree
 ·exact Or.inr (Or.inl hhi)
 rcases hb with h | h | h | h | h | h | ⟨heq,h1 | h2 | h3 | h4 | h5⟩ | ⟨heq,⟨_,h1⟩ | ⟨_,h2⟩⟩
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (.inl h))
 ·exact .inr (.inr (.inr (.inl h)))
 ·exact .inr (.inr (.inr (.inr (.inl h))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq,.inl h1⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq,.inr (.inl (by omega))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq,.inr (.inl (by omega))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq,.inr (.inl (by omega))⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq,.inr (.inr h5)⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq,.inl h1⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq,.inr h2⟩))))))
end Transfer32_34_G5
end ProximityPrize.SubmissionBinaryLower.ucG
