import ProximityPrize.SubmissionBinaryLower.JAffine53
import ProximityPrize.SubmissionBinaryLower.CombJoint73
set_option Elab.async false
set_option linter.all false
section _Merged_ConstJoint73
section _Merged_SlotJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
abbrev I:=Fin 5 ⊕ Fin 3
noncomputable def orb (q:F[X]):I -> F[X]:=
 orbit 4 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0) + (if i=j+1 then y^(2^j) else 0)
lemma extract (q:F[X])(a:q.natDegree<=2)(i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err;rw[<-pow_mul,<-pow_add]
 have co (n:ℕ): (q^(2^(9+j))).coeff (n*2^(9+j)) = q.coeff n^(2^(9+j)):=by
  rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 .subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 .subst i
  rw[if_pos rfl,zero_add,<-Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add];rcases lt_or_gt_of_ne h with l|l
 .by_contra ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne;have c:r≠0:=by intro b;rw[b,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero c);omega
 .apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow];have le:q.natDegree*2^(9+j)<=2*2^(9+j):=Nat.mul_le_mul_right _ a;rw[<-pow_succ'] at le;rw[Nat.mul_comm];exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
lemma quiet (q:F[X])(c:q.natDegree<=2)(j:Fin 3)(k:ℕ)(d:4<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt;rw[natDegree_pow];have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) d
 have:=Nat.mul_le_mul a c;omega
lemma base (q:F[X])(b:q.natDegree<=2)(v:I -> F)(a:(∑ j,C (v j)*orb η q j)=0)(w:List BF64)(d:w.length=5):
 ∑ j,v j*η (dot 4 w (labels 4 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 4 w) a;rw[read_zero,read_sum] at h;refine Eq.trans (Finset.sum_congr rfl ?_) h;intro j _;rw[read_scale,<-ui0];congr 1;apply read_agree;intro k lo hi
 symm
 rcases j with j|j
 .rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne;obtain ⟨r,hr,_⟩:=uiL _ _ _ ne;have c:r≠0:=by intro a;rw[a,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero c);have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 .rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q b j k lo,add_zero]
def offset:I -> ℕ -> F
 | .inl j,k=>err x y k j.val
 | .inr _,_=>0
def fixTerm (k:ℕ)(w:List BF64)(j:I):BF64 :=
 dot 4 w (labels 4 2 low7 high7 j) + atIndex (labels 4 2 low7 high7 j) (9+k)
lemma late (q:F[X])(a:q.natDegree<=2)(v:I -> F)(b:(∑ j,C (v j)*orb η q j)=0)(w:List BF64)(c:w.length=5)(k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X]=>p.coeff (2^(9+k))) b
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q a v b w c
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,<-Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,<-mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 .rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q a,offset]
 .rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q a j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end _Merged_SlotJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private lemma eqc0:labels 4 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private lemma eqc1:labels 4 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private lemma eqc2:labels 4 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private lemma eqc3:labels 4 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab,elt 0xac146d65da91909b]
private lemma eqc4:labels 4 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private lemma eqc5:labels 4 2 low7 high7 (Sum.inr 0)=c5:=by decide +kernel
private def c6:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private lemma eqc6:labels 4 2 low7 high7 (Sum.inr 1)=c6:=by decide +kernel
private def c7:List BF64:=[0,0,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
private lemma eqc7:labels 4 2 low7 high7 (Sum.inr 2)=c7:=by decide +kernel
def d0:List BF64:=[elt 0x6832297f7d60019a,elt 0x9faab48ce769bd11,elt 0x7b8c6269b1fadabe,elt 0x1ba3a6eab7e94b23,elt 0xad1ef344b12cc854]
lemma uAbG: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
lemma uAbH: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbI: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbJ: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAbK: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbL: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 0xee9781f0fc6f6f8:=by rw[eqc5];decide +kernel
lemma uAbM: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 0x55f0c2ee4bb601e:=by rw[eqc6];decide +kernel
lemma uAbN: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 0x4604a54f7c68fe53:=by rw[eqc7];decide +kernel
def d1:List BF64:=[elt 0x60d6a3b8be991c01,elt 0xa26a1dfe22d68d31,elt 0x58a5a73b58c49962,elt 0x8fc9a4c6b1229f6e,elt 0xd0c3071a8beb4053]
lemma uAbW: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbX: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
lemma uAbY: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbZ: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAba: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbb: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 0x7f484eab398e64e6:=by rw[eqc5];decide +kernel
lemma uAbc: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 0x73b384c34ffb3dee:=by rw[eqc6];decide +kernel
lemma uAbd: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 0x73bae23d2f978667:=by rw[eqc7];decide +kernel
def d2:List BF64:=[elt 0x86711028afc37da,elt 0x9dde023456f361e2,elt 0xa0a7c0c7a055a37,elt 0x912bd56e0e7f4b89,elt 0xc43948407f47c065]
lemma uAbe: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbf: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbg: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
lemma uAbh: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAbi: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbj: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 0x6d6275e193fdcc4a:=by rw[eqc5];decide +kernel
lemma uAbk: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 0x8a3ffa57c1e8952:=by rw[eqc6];decide +kernel
lemma uAbl: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 0xace5aae0f10026d1:=by rw[eqc7];decide +kernel
def d3:List BF64:=[elt 0xe6291d01d7f07400,elt 0x40827364d0400059,elt 0xe7e67e992582eeb1,elt 0xfc70333c63a5cda6,elt 0xc5eac63bc43723d1]
lemma uAbm: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbn: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbo: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbp: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
lemma uAbq: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbr: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 0xf7c40732f4d426d6:=by rw[eqc5];decide +kernel
lemma uAbs: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 0x6392b66713c5e648:=by rw[eqc6];decide +kernel
lemma uAbt: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 0x21c8e89c19cece14:=by rw[eqc7];decide +kernel
def d4:List BF64:=[elt 0x3d11d6a20be56478,elt 0x9893d4b8a1aebec1,elt 0xdf533043ce293268,elt 0xe8e7607bde8f07ba,elt 0xd126ff51c2ada2c0]
lemma uAbu: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbv: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbw: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbx: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAby: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
lemma uAbz: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 0xb0229d679c8e4a85:=by rw[eqc5];decide +kernel
lemma uAb0: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 0xd0dc75ac22b50459:=by rw[eqc6];decide +kernel
lemma uAb1: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 0x235da84adbd5db52:=by rw[eqc7];decide +kernel
def d5:List BF64:=[elt 0xb5a72d4efd27031b,elt 0x58ec376f2305a8ae,elt 0x56e728c76f0bbe6a,elt 0x301daad8120ef3be,elt 0x1aa4c72b5e6781ca]
lemma uAb2: fixTerm 0 d5 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAb3: fixTerm 0 d5 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAb4: fixTerm 0 d5 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAb5: fixTerm 0 d5 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAb6: fixTerm 0 d5 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAb7: fixTerm 0 d5 (Sum.inr 0) = elt 0x3b57b1b89169f006:=by rw[fixTerm,eqc5];decide +kernel
lemma uAb8: fixTerm 0 d5 (Sum.inr 1) = elt 0xa16c0cb7f31a441f:=by rw[fixTerm,eqc6];decide +kernel
lemma uAb9: fixTerm 0 d5 (Sum.inr 2) = elt 0x5da9c963f3cfd290:=by rw[fixTerm,eqc7];decide +kernel
def d6:List BF64:=[elt 0x84378b500bea262e,elt 0xc79721a9aa6b2867,elt 0xb1cbe58d2c04a6b4,elt 0x2de50c49361445f7,elt 0xee7c036a0ba18d6e]
lemma uAcA: fixTerm 1 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcB: fixTerm 1 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcC: fixTerm 1 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcD: fixTerm 1 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcE: fixTerm 1 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcF: fixTerm 1 d6 (Sum.inr 0) = elt 0xbf09caa0725b0f54:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcG: fixTerm 1 d6 (Sum.inr 1) = elt 0x553c583e243e1bd7:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcH: fixTerm 1 d6 (Sum.inr 2) = elt 0x725204af484d875c:=by rw[fixTerm,eqc7];decide +kernel
def d7:List BF64:=[elt 0x1de54302898fe187,elt 0xf56d098ba6a0087c,elt 0x923051ee07f79602,elt 0x8fe591b13cd31dd,elt 0x31e8108bad71d7a2]
lemma uAcI: fixTerm 2 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcJ: fixTerm 2 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcK: fixTerm 2 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcL: fixTerm 2 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcM: fixTerm 2 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcN: fixTerm 2 d7 (Sum.inr 0) = elt 0x3dee6715b2fe18d:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcO: fixTerm 2 d7 (Sum.inr 1) = elt 0x948c15590dc32902:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcP: fixTerm 2 d7 (Sum.inr 2) = elt 0xbe47e64faee96bd6:=by rw[fixTerm,eqc7];decide +kernel
def d8:List BF64:=[elt 0x8d0c4287c98e44f7,elt 0x9e053d19ed6072db,elt 0xd03084a9ddc757a0,elt 0xb0b6d795f64f7d41,elt 0x792b2bc850eb3b8]
lemma uAcQ: fixTerm 3 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcR: fixTerm 3 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcS: fixTerm 3 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcT: fixTerm 3 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcU: fixTerm 3 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcV: fixTerm 3 d8 (Sum.inr 0) = elt 0x2666d47d2e1de1f4:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcW: fixTerm 3 d8 (Sum.inr 1) = elt 0x4a690e019dbbed9:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcX: fixTerm 3 d8 (Sum.inr 2) = elt 0x1f94d1fe43b479c7:=by rw[fixTerm,eqc7];decide +kernel
def d9:List BF64:=[0,0,0,0,0]
lemma uAcY: fixTerm 4 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcZ: fixTerm 4 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAca: fixTerm 4 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcb: fixTerm 4 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcc: fixTerm 4 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcd: fixTerm 4 d9 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAce: fixTerm 4 d9 (Sum.inr 1) = 1:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcf: fixTerm 4 d9 (Sum.inr 2) = elt 0x42f5ae8b514a0712:=by rw[fixTerm,eqc7];decide +kernel
def d10:List BF64:=[0,0,0,0,0]
lemma uAbO: fixTerm 5 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAbP: fixTerm 5 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAbQ: fixTerm 5 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAbR: fixTerm 5 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAbS: fixTerm 5 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAbT: fixTerm 5 d10 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAbU: fixTerm 5 d10 (Sum.inr 1) = 0:=by rw[fixTerm,eqc6];decide +kernel
lemma uAbV: fixTerm 5 d10 (Sum.inr 2) = 1:=by rw[fixTerm,eqc7];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end _Merged_ConstJoint73
section _Merged_MinorJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F)(p:Row):Prop:=
 atPoint η x y p.a*d+atPoint η x y p.b*e+atPoint η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private lemma vanish (a b c d e f g h i u v w:F)(p:a*u+b*v+c*w=0)(q:d*u+e*v+f*w=0)(r:g*u+h*v+i*w=0)(j:¬(u=0 /\ v=0 /\ w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply j
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 .linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 .linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 .linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
lemma needed {u v w:F}(a:¬(u=0 /\ v=0 /\ w=0))
 {p q r:Row}(b:cond η x y u v w p)(c:cond η x y u v w q)(d:cond η x y u v w r) :
 atPoint η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq];exact vanish _ _ _ _ _ _ _ _ _ _ _ _ b c d a
def row0:Row:=⟨[(0,0,elt 0x3b57b1b89169f006),(1,0,elt 0xee9781f0fc6f6f8)],
 [(0,0,elt 0xa16c0cb7f31a441f),(1,0,elt 0x55f0c2ee4bb601e)],
 [(0,0,elt 0x5da9c963f3cfd290),(1,0,elt 0x4604a54f7c68fe53)]⟩
def row1:Row:=⟨[(0,0,elt 0xbf09caa0725b0f54),(0,1,elt 0xee9781f0fc6f6f8),(2,0,elt 0x7f484eab398e64e6)],
 [(0,0,elt 0x553c583e243e1bd7),(0,1,elt 0x55f0c2ee4bb601e),(2,0,elt 0x73b384c34ffb3dee)],
 [(0,0,elt 0x725204af484d875c),(0,1,elt 0x4604a54f7c68fe53),(2,0,elt 0x73bae23d2f978667)]⟩
def row2:Row:=⟨[(0,0,elt 0x3dee6715b2fe18d),(0,2,elt 0x7f484eab398e64e6),(4,0,elt 0x6d6275e193fdcc4a)],
 [(0,0,elt 0x948c15590dc32902),(0,2,elt 0x73b384c34ffb3dee),(4,0,elt 0x8a3ffa57c1e8952)],
 [(0,0,elt 0xbe47e64faee96bd6),(0,2,elt 0x73bae23d2f978667),(4,0,elt 0xace5aae0f10026d1)]⟩
def row3:Row:=⟨[(0,0,elt 0x2666d47d2e1de1f4),(0,4,elt 0x6d6275e193fdcc4a),(8,0,elt 0xf7c40732f4d426d6)],
 [(0,0,elt 0x4a690e019dbbed9),(0,4,elt 0x8a3ffa57c1e8952),(8,0,elt 0x6392b66713c5e648)],
 [(0,0,elt 0x1f94d1fe43b479c7),(0,4,elt 0xace5aae0f10026d1),(8,0,elt 0x21c8e89c19cece14)]⟩
def row4:Row:=⟨[(0,8,elt 0xf7c40732f4d426d6),(16,0,elt 0xb0229d679c8e4a85)],
 [(0,0,1),(0,8,elt 0x6392b66713c5e648),(16,0,elt 0xd0dc75ac22b50459)],
 [(0,0,elt 0x42f5ae8b514a0712),(0,8,elt 0x21c8e89c19cece14),(16,0,elt 0x235da84adbd5db52)]⟩
def row5:Row:=⟨[(0,16,elt 0xb0229d679c8e4a85)],
 [(0,16,elt 0xd0dc75ac22b50459)],
 [(0,0,1),(0,16,elt 0x235da84adbd5db52)]⟩
private lemma okm012:minor row0 row1 row2=m012:=by decide +kernel
private lemma okm013:minor row0 row1 row3=m013:=by decide +kernel
private lemma okm023:minor row0 row2 row3=m023:=by decide +kernel
private lemma uCcO:minor row2 row3 row5=(twice m235r):=by decide +kernel
private lemma uCcP:minor row2 row4 row5=(twice m245r):=by decide +kernel
private lemma uCcQ:minor row3 row4 row5=(twice (twice m345rr)):=by decide +kernel
lemma onlyZero (u v w:F)(h0:cond η x y u v w row0)(h1:cond η x y u v w row1)(h2:cond η x y u v w row2)(h3:cond η x y u v w row3)(h4:cond η x y u v w row4)(h5:cond η x y u v w row5)
 : u=0 /\ v=0 /\ w=0:=by
 by_contra nz
 apply uAd6 η x y
 .have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t;exact t
 .have t:=needed η x y nz h0 h1 h3
  rw[okm013] at t;exact t
 .have t:=needed η x y nz h0 h2 h3
  rw[okm023] at t;exact t
 .have t:=needed η x y nz h2 h3 h5
  rw[uCcO,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=needed η x y nz h2 h4 h5
  rw[uCcP,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=needed η x y nz h3 h4 h5
  rw[uCcQ,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end _Merged_MinorJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
variable (q:F[X])(dq:q.natDegree<=2)(v:I -> F)(hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private lemma uAB8: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 0xee9781f0fc6f6f8) + v (Sum.inr 1)*η (elt 0x55f0c2ee4bb601e) + v (Sum.inr 2)*η (elt 0x4604a54f7c68fe53):=by
 have h:=base η q dq v hz d0 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uAB9: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 0x7f484eab398e64e6) + v (Sum.inr 1)*η (elt 0x73b384c34ffb3dee) + v (Sum.inr 2)*η (elt 0x73bae23d2f978667):=by
 have h:=base η q dq v hz d1 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACA: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 0x6d6275e193fdcc4a) + v (Sum.inr 1)*η (elt 0x8a3ffa57c1e8952) + v (Sum.inr 2)*η (elt 0xace5aae0f10026d1):=by
 have h:=base η q dq v hz d2 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACB: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 0xf7c40732f4d426d6) + v (Sum.inr 1)*η (elt 0x6392b66713c5e648) + v (Sum.inr 2)*η (elt 0x21c8e89c19cece14):=by
 have h:=base η q dq v hz d3 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACC: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 0xb0229d679c8e4a85) + v (Sum.inr 1)*η (elt 0xd0dc75ac22b50459) + v (Sum.inr 2)*η (elt 0x235da84adbd5db52):=by
 have h:=base η q dq v hz d4 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d5 rfl 0;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz] at h;simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d6 rfl 1;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=(q.coeff 2^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz,uAB9 η q dq v hz] at h;simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d7 rfl 2;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=(q.coeff 2^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB9 η q dq v hz,uACA η q dq v hz] at h;simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d8 rfl 3;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=(q.coeff 2^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACA η q dq v hz,uACB η q dq v hz] at h;simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d9 rfl 4;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=(q.coeff 2^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACB η q dq v hz,uACC η q dq v hz] at h;simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d10 rfl 5;rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=(q.coeff 2^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACC η q dq v hz] at h;simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
lemma independent (a:v≠0):False:=by
 have g:=onlyZero η _ _ _ _ _
  (check0 η q dq v hz)
  (check1 η q dq v hz)
  (check2 η q dq v hz)
  (check3 η q dq v hz)
  (check4 η q dq v hz)
  (check5 η q dq v hz)
 apply a;funext j;obtain ⟨g0,g1,g2⟩:=g;rcases j with j|j
 .fin_cases j
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB8 η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB9 η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACA η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACB η q dq v hz
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACC η q dq v hz
 .fin_cases j
  .exact g0
  .exact g1
  .exact g2
omit dq hz in
lemma uDCV {S:Source F} {p:F[X]}(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(g:S.e.natDegree=0)(a:p.natDegree<=2):Cut S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top;have d:=f.jd;have b:2^4*S.U.natDegree<=2^(7+7):=by omega
 have c:2^2*S.J.natDegree<=2^(7+7):=by omega
 change Frame S (2^9) 4096 _ _ _ at f;obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f g;let u:=linear η low7+q^(2^9);let v:=linear η high7+q;apply sparse_cut S (orbit 4 2 u v) 7 7
 .rintro (i|i)
  .exact ((ueW η low7).add ((u1C (dq.trans a)).twist 9)).twist _
  .exact ((ueW η high7).add (u1C (dq.trans a))).twist _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= 4 by omega))).trans b
  .change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= 2 by omega))).trans c
 .rintro (i|i) R _ _ σ x y nil hJ hU he
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 .intro v ne hz
  exact independent η q (dq.trans a) v hz ne
 .simp
end ProximityPrize.SubmissionBinaryLower.ucG.utT
