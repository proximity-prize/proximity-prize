import ProximityPrize.SubmissionBinaryLower.JAffine53
import ProximityPrize.SubmissionBinaryLower.PolyJoint73
set_option Elab.async false
set_option linter.all false
section _Merged_ConstTiny73
section _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
abbrev I:=Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I -> F[X]:=
 orbit 5 2 (linear η low7+q^(2^9)) (linear η high7+q)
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
lemma quiet (q:F[X])(c:q.natDegree<=1)(j:Fin 3)(k:ℕ)(d:3<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt;rw[natDegree_pow];have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) d
 have:=Nat.mul_le_mul a c;omega
lemma base (q:F[X])(b:q.natDegree<=1)(v:I -> F)(a:(∑ j,C (v j)*orb η q j)=0)(w:List BF64)(d:w.length=6):
 ∑ j,v j*η (dot 3 w (labels 5 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 3 w) a;rw[read_zero,read_sum] at h;refine Eq.trans (Finset.sum_congr rfl ?_) h;intro j _;rw[read_scale,<-ui0];congr 1;apply read_agree;intro k lo hi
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
 dot 3 w (labels 5 2 low7 high7 j) + atIndex (labels 5 2 low7 high7 j) (9+k)
lemma late (q:F[X])(a:q.natDegree<=1)(v:I -> F)(b:(∑ j,C (v j)*orb η q j)=0)(w:List BF64)(c:w.length=6)(k:ℕ):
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
    extract q (show q.natDegree<=2 by omega),offset]
 .rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q a j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private lemma eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private lemma eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private lemma eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private lemma eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab,elt 0xac146d65da91909b]
private lemma eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[0,0,0,0,0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400,elt 0xd3961010f632ef35,elt 0xfa345bb09a6a9cb4]
private lemma eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide +kernel
private def c6:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private lemma eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide +kernel
private def c7:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private lemma eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide +kernel
private def c8:List BF64:=[0,0,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
private lemma eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide +kernel
def d0:List BF64:=[elt 0x2718369acf3cdc44,elt 0xf5f1b228861d2da8,elt 0x9932c18491918b35,elt 0xf8355e8d001a7a12,elt 0xdc7dc25d3d55827,elt 0x225cae1e5e1e0daf]
lemma uAbG: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
lemma uAbH: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbI: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbJ: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAbK: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbL: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
lemma uAbM: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x4957a42163d02944:=by rw[eqc6];decide +kernel
lemma uAbN: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x8613a057820cf752:=by rw[eqc7];decide +kernel
lemma uBgu: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x2b2fd16944269610:=by rw[eqc8];decide +kernel
def d1:List BF64:=[elt 0x9f89dac2d4f1911b,elt 0x289c1dea5bc508f0,elt 0x8502b2e0f37be9c3,elt 0x51b36a7f24f2b1ab,elt 0xa7ce398d17f52f5,elt 0xeeeb56026a350830]
lemma uAbW: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbX: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
lemma uAbY: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbZ: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAba: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbb: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
lemma uAbc: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x3ecda15d9e5e0a45:=by rw[eqc6];decide +kernel
lemma uAbd: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x9cc1eceb5055a313:=by rw[eqc7];decide +kernel
lemma uBg5: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0xe206672c13c8d31c:=by rw[eqc8];decide +kernel
def d2:List BF64:=[elt 0xfb1ca7cbd5ab74b3,elt 0xdeca8e81ad8a7ef6,elt 0x66d975e1145f8aeb,elt 0xc6052544fa7516a,elt 0xe6e804b3030d5bf1,elt 0x4353023eed1c27cc]
lemma uAbe: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbf: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbg: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
lemma uAbh: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAbi: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbj: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
lemma uAbk: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x2aae7194e5710c8a:=by rw[eqc6];decide +kernel
lemma uAbl: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x7e8403eaee2298c7:=by rw[eqc7];decide +kernel
lemma uBg6: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x42fa2cb1dc735082:=by rw[eqc8];decide +kernel
def d3:List BF64:=[elt 0x24f72c46b3ae3310,elt 0x2c49c79540115b10,elt 0x6f140733dcb6f366,elt 0x5a3210902c983afe,elt 0xa0f5343b98dc3e61,elt 0x8495e5df2c2ba767]
lemma uAbm: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbn: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbo: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbp: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
lemma uAbq: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAbr: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
lemma uAbs: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0xf5f15e5558ec7d59:=by rw[eqc6];decide +kernel
lemma uAbt: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x3994f574d0059b09:=by rw[eqc7];decide +kernel
lemma uBg7: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x40f0c3c55d4b4351:=by rw[eqc8];decide +kernel
def d4:List BF64:=[elt 0xffd033c34d54351f,elt 0x67a07c53760a0ed3,elt 0x6be239c732abee2c,elt 0xc264b92037838399,elt 0xf2694f398e03147,elt 0xde8de4e756932bfc]
lemma uAbu: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAbv: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAbw: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAbx: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAby: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
lemma uAbz: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
lemma uAb0: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x7f05363a283ae44d:=by rw[eqc6];decide +kernel
lemma uAb1: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x511761c708a4a9a3:=by rw[eqc7];decide +kernel
lemma uBg8: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x47eefbebde9044d6:=by rw[eqc8];decide +kernel
def d5:List BF64:=[elt 0x6358249561662ec5,elt 0xba5a1f004d712ec8,elt 0xfc487f176d1650b3,elt 0x17d48b7de99f5f1,elt 0x8033b00bbce221e0,elt 0xf81e48e803e9da9e]
lemma uAb2: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
lemma uAb3: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
lemma uAb4: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
lemma uAb5: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
lemma uAb6: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
lemma uAb7: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5)) = 1:=by rw[eqc5];decide +kernel
lemma uAb8: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0xd26336e6dc0a895b:=by rw[eqc6];decide +kernel
lemma uAb9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0xbf40ebc8abdb30a:=by rw[eqc7];decide +kernel
lemma uBg9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0xb5b84afb444ce89e:=by rw[eqc8];decide +kernel
def d6:List BF64:=[elt 0x3bce3d4611dd2917,elt 0x9427863e0fa7b1c8,elt 0x32b06582305d6e96,elt 0xde607acbf8966ca,elt 0xde5361fec058907c,elt 0x22034393e4d06243]
lemma uAcA: fixTerm 0 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcB: fixTerm 0 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcC: fixTerm 0 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcD: fixTerm 0 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcE: fixTerm 0 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcF: fixTerm 0 d6 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcG: fixTerm 0 d6 (Sum.inr 0) = elt 0x429ffa205f7149de:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcH: fixTerm 0 d6 (Sum.inr 1) = elt 0xf6e7846a99cbb867:=by rw[fixTerm,eqc7];decide +kernel
lemma uBhA: fixTerm 0 d6 (Sum.inr 2) = elt 0xf3233b82445a26aa:=by rw[fixTerm,eqc8];decide +kernel
def d7:List BF64:=[elt 0x685ee1df5989010,elt 0x86ac1b04ea82b307,elt 0x10c7b2ff797b7dd2,elt 0x75c43da96d4a7618,elt 0x7a054f3beb9ee554,elt 0x9e851bbec6bc545]
lemma uAcI: fixTerm 1 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcJ: fixTerm 1 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcK: fixTerm 1 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcL: fixTerm 1 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcM: fixTerm 1 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcN: fixTerm 1 d7 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcO: fixTerm 1 d7 (Sum.inr 0) = elt 0x934ce373a5b2b6fc:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcP: fixTerm 1 d7 (Sum.inr 1) = elt 0x39368351fcf8dcf:=by rw[fixTerm,eqc7];decide +kernel
lemma uBhB: fixTerm 1 d7 (Sum.inr 2) = elt 0xab72224003727c4a:=by rw[fixTerm,eqc8];decide +kernel
def d8:List BF64:=[elt 0xdbc18fe0f78aea3e,elt 0x482ec6d99b1dbd3d,elt 0xc1f61193ec427ae,elt 0x860a803520786815,elt 0x6f8f02a6a58b7a6,elt 0xd18e457110cc0a67]
lemma uAcQ: fixTerm 2 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcR: fixTerm 2 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAcS: fixTerm 2 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcT: fixTerm 2 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcU: fixTerm 2 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcV: fixTerm 2 d8 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAcW: fixTerm 2 d8 (Sum.inr 0) = elt 0xbc7ac186f9477c39:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcX: fixTerm 2 d8 (Sum.inr 1) = elt 0xb06fc1e85da86bbb:=by rw[fixTerm,eqc7];decide +kernel
lemma uBhC: fixTerm 2 d8 (Sum.inr 2) = elt 0x9140ccac0d16efd4:=by rw[fixTerm,eqc8];decide +kernel
def d9:List BF64:=[elt 0xee66cdee688459b7,elt 0xadbc7bced4dcba2e,elt 0xe7305e7c6be87ed0,elt 0x25d7aa4ab81470fd,elt 0x73db04b4126ec5c3,elt 0xb0113a5eb9a2bca6]
lemma uAcY: fixTerm 3 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAcZ: fixTerm 3 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAca: fixTerm 3 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAcb: fixTerm 3 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAcc: fixTerm 3 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAcd: fixTerm 3 d9 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAce: fixTerm 3 d9 (Sum.inr 0) = elt 0x3033c58f7d4a1fc4:=by rw[fixTerm,eqc6];decide +kernel
lemma uAcf: fixTerm 3 d9 (Sum.inr 1) = elt 0x391f5d012e8742d3:=by rw[fixTerm,eqc7];decide +kernel
lemma uBhD: fixTerm 3 d9 (Sum.inr 2) = elt 0xe1de39f381a51c48:=by rw[fixTerm,eqc8];decide +kernel
def d10:List BF64:=[elt 0x7cea5ff535288481,elt 0xfb20551141ae228c,elt 0x33c4b8c899a97d62,elt 0x1769d3ac2f4a3046,elt 0x4ebe753ad51d402,elt 0x29543a9aee6205]
lemma uAbO: fixTerm 4 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uAbP: fixTerm 4 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uAbQ: fixTerm 4 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uAbR: fixTerm 4 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uAbS: fixTerm 4 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uAbT: fixTerm 4 d10 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uAbU: fixTerm 4 d10 (Sum.inr 0) = elt 0x6f01c86b17db313b:=by rw[fixTerm,eqc6];decide +kernel
lemma uAbV: fixTerm 4 d10 (Sum.inr 1) = elt 0xf3a8e1cde49a5d08:=by rw[fixTerm,eqc7];decide +kernel
lemma uBgv: fixTerm 4 d10 (Sum.inr 2) = elt 0xe92306e930218d7d:=by rw[fixTerm,eqc8];decide +kernel
def d11:List BF64:=[0,0,0,0,0,0]
lemma uBgw: fixTerm 5 d11 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
lemma uBgx: fixTerm 5 d11 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
lemma uBgy: fixTerm 5 d11 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
lemma uBgz: fixTerm 5 d11 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
lemma uBg0: fixTerm 5 d11 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
lemma uBg1: fixTerm 5 d11 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
lemma uBg2: fixTerm 5 d11 (Sum.inr 0) = 0:=by rw[fixTerm,eqc6];decide +kernel
lemma uBg3: fixTerm 5 d11 (Sum.inr 1) = 0:=by rw[fixTerm,eqc7];decide +kernel
lemma uBg4: fixTerm 5 d11 (Sum.inr 2) = 1:=by rw[fixTerm,eqc8];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end _Merged_ConstTiny73
section _Merged_MinorTiny73
section _Merged_CombTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
private def _ut (n w:ℕ):Table:=
 Nat.rec (motive:=fun _=>ℕ->Table) (fun _=>[])
  (fun _ ih w=>(w>>>70&&&63,w>>>64&&&63,elt (w&&&0xffffffffffffffff))::ih (w>>>76)) n w
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
def m012:Table:=_ut 8 0x1c0224f55482d2e37d91807654e4c16097668a14042efbc10536cc21e100f9f07a64c49ba7930c0e55464842da5fd6d080703d6a877c8f41d004083a224933e3497f70007267c99ff0c5f4cc
private def wm012:Table:=_ut 3 0x80422091d058bc4e67040ff88ae6cfb2e1bcf0004405ae2e1594e65d
private def pm012:Table:=_ut 10 0x24054fb8f1fb8b0836520011644292af2a30ca1c0febdd2750ce1136b1800d4a183cdc23c410140c7f2f718fc86b21d1007108c9bc039284380c07fbcfa9c4bd025d408035415a5696141407040332844182131b94100003d083903e887ec5
private lemma eqm012: times wm012 m012 = pm012:=by decide +kernel
def m123r:Table:=_ut 8 0x1c0535039994007e5eb180923e77fa86d796b61407c14bbf08f288f2310049d9b635d01712b50c0e8bd691fb061fd79080d172166574e085b70403f748f5c00dcb4940009ab3ad936290a4ff
private def wm123r:Table:=_ut 3 0x808b0e818a03e7eaa1040714ed432dfbfc33e0009fd7a9cc77db80ee
private def pm123r:Table:=_ut 10 0x2404565f830f56ccc1c200f7457c907e1469a11c0ae7977f1bde0c9c41801fc8006b6489eec814008470a5cf3bc45c8100dd252ada3a018cd80c09003eed070b88d520807159fef8968f0fc9040b7da3ee2b2cb9ef1000ae07009aed98de29
private lemma uCAd: times wm123r m123r = pm123r:=by decide +kernel
def m234rr:Table:=_ut 8 0x1c0129b07af93026feb180b7429202fa1dfee8140768a28249cdd4de2100cf216e6f42ef19160c0bf2dd0b89276fca9080cc8be5fe37b4e3eb040fcb820b38058ec420005174d786d9988f5f
private def uD1s:Table:=_ut 3 0x801042d1ba32536a72040a1ede550dc20f15b00041bad2a65282354d
private def uBBB:Table:=_ut 10 0x240119e772f4ddc4f79200e6213e02d13e596b1c0f7fcbe288c05fb92180623162aa798e79c0140dad2b4ab1d6bbcb01004ace8969d428194d0c0959ba3d2f555aceb0805d59b655a5196efc04055595487222971bf0006af1bad5d768f944
private lemma uCAe: times uD1s m234rr = uBBB:=by decide +kernel
def uAiM:Table:=_ut 8 0x1c0d657dfd76e3a2f081806eb26f26d20880c1140936a7c3123ec4bfd1000a4892508b8258bd0c0dd6b2be9ce4a1afa080c97b340f422e9507040238af49937f553bb000e1f82c01ffa72c14
private def uD1u:Table:=_ut 1 0x5f0a956780a01543
private def uBBD:Table:=_ut 8 0x1c0a7381bac3d04213d18070b37afdc1245318140156749ef12514b65100e6e36a0fedbb11ad0c07a24b79ece3d046d080194112fba5827532040d1ab2e7db1d3560f000c72639df047859a9
private lemma uCAi: times uD1u uAiM = uBBD:=by decide +kernel
private lemma eqsum: (join uBBD (join uBBB (join pm123r (join pm012 [])))) = [(0,0,1)]:=by decide +kernel
lemma uAd6 (d:atPoint η x y m012=0)(c:atPoint η x y m123r=0)(b:atPoint η x y m234rr=0)(a:atPoint η x y uAiM=0)
 : False:=by
 have t:=congrArg (atPoint η x y) eqsum;rw[join_eq,<-uCAi,times_eq,a,mul_zero,zero_add,join_eq,<-uCAe,times_eq,b,mul_zero,zero_add,join_eq,<-uCAd,times_eq,c,mul_zero,zero_add,join_eq,<-eqm012,times_eq,d,mul_zero,zero_add,atPoint,atPoint,atPoint,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t;exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end _Merged_CombTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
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
def row0:Row:=⟨[(0,0,elt 0x429ffa205f7149de),(1,0,elt 0x4957a42163d02944)],
 [(0,0,elt 0xf6e7846a99cbb867),(1,0,elt 0x8613a057820cf752)],
 [(0,0,elt 0xf3233b82445a26aa),(1,0,elt 0x2b2fd16944269610)]⟩
def row1:Row:=⟨[(0,0,elt 0x934ce373a5b2b6fc),(2,0,elt 0x3ecda15d9e5e0a45)],
 [(0,0,elt 0x39368351fcf8dcf),(2,0,elt 0x9cc1eceb5055a313)],
 [(0,0,elt 0xab72224003727c4a),(2,0,elt 0xe206672c13c8d31c)]⟩
def row2:Row:=⟨[(0,0,elt 0xbc7ac186f9477c39),(4,0,elt 0x2aae7194e5710c8a)],
 [(0,0,elt 0xb06fc1e85da86bbb),(4,0,elt 0x7e8403eaee2298c7)],
 [(0,0,elt 0x9140ccac0d16efd4),(4,0,elt 0x42fa2cb1dc735082)]⟩
def row3:Row:=⟨[(0,0,elt 0x3033c58f7d4a1fc4),(8,0,elt 0xf5f15e5558ec7d59)],
 [(0,0,elt 0x391f5d012e8742d3),(8,0,elt 0x3994f574d0059b09)],
 [(0,0,elt 0xe1de39f381a51c48),(8,0,elt 0x40f0c3c55d4b4351)]⟩
def row4:Row:=⟨[(0,0,elt 0x6f01c86b17db313b),(16,0,elt 0x7f05363a283ae44d)],
 [(0,0,elt 0xf3a8e1cde49a5d08),(16,0,elt 0x511761c708a4a9a3)],
 [(0,0,elt 0xe92306e930218d7d),(16,0,elt 0x47eefbebde9044d6)]⟩
def row5:Row:=⟨[(32,0,elt 0xd26336e6dc0a895b)],
 [(32,0,elt 0xbf40ebc8abdb30a)],
 [(0,0,1),(32,0,elt 0xb5b84afb444ce89e)]⟩
private lemma okm012:minor row0 row1 row2=m012:=by decide +kernel
private lemma uCcM:minor row1 row2 row3=(twice m123r):=by decide +kernel
private lemma uCcN:minor row2 row3 row4=(twice (twice m234rr)):=by decide +kernel
private lemma uCcR:minor row3 row4 row5=(twice (twice (twice uAiM))):=by decide +kernel
lemma onlyZero (u v w:F)(h0:cond η x y u v w row0)(h1:cond η x y u v w row1)(h2:cond η x y u v w row2)(h3:cond η x y u v w row3)(h4:cond η x y u v w row4)(h5:cond η x y u v w row5)
 : u=0 /\ v=0 /\ w=0:=by
 by_contra nz
 apply uAd6 η x y
 .have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t;exact t
 .have t:=needed η x y nz h1 h2 h3
  rw[uCcM,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=needed η x y nz h2 h3 h4
  rw[uCcN,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=needed η x y nz h3 h4 h5
  rw[uCcR,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end _Merged_MinorTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
variable (q:F[X])(dq:q.natDegree<=1)(v:I -> F)(hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private lemma uAB8: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 0x4957a42163d02944) + v (Sum.inr 1)*η (elt 0x8613a057820cf752) + v (Sum.inr 2)*η (elt 0x2b2fd16944269610):=by
 have h:=base η q dq v hz d0 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN,uBgu] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uAB9: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 0x3ecda15d9e5e0a45) + v (Sum.inr 1)*η (elt 0x9cc1eceb5055a313) + v (Sum.inr 2)*η (elt 0xe206672c13c8d31c):=by
 have h:=base η q dq v hz d1 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd,uBg5] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACA: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 0x2aae7194e5710c8a) + v (Sum.inr 1)*η (elt 0x7e8403eaee2298c7) + v (Sum.inr 2)*η (elt 0x42fa2cb1dc735082):=by
 have h:=base η q dq v hz d2 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl,uBg6] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACB: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 0xf5f15e5558ec7d59) + v (Sum.inr 1)*η (elt 0x3994f574d0059b09) + v (Sum.inr 2)*η (elt 0x40f0c3c55d4b4351):=by
 have h:=base η q dq v hz d3 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt,uBg7] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uACC: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 0x7f05363a283ae44d) + v (Sum.inr 1)*η (elt 0x511761c708a4a9a3) + v (Sum.inr 2)*η (elt 0x47eefbebde9044d6):=by
 have h:=base η q dq v hz d4 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1,uBg8] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma uBN2: v (Sum.inl 5)=v (Sum.inr 0)*η (elt 0xd26336e6dc0a895b) + v (Sum.inr 1)*η (elt 0xbf40ebc8abdb30a) + v (Sum.inr 2)*η (elt 0xb5b84afb444ce89e):=by
 have h:=base η q dq v hz d5 rfl;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9,uBg9] at h;simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h;exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d6 rfl 0;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH,uBhA] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz] at h;simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d7 rfl 1;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP,uBhB] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB9 η q dq v hz] at h;simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d8 rfl 2;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX,uBhC] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACA η q dq v hz] at h;simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d9 rfl 3;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf,uBhD] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACB η q dq v hz] at h;simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d10 rfl 4;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV,uBgv] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACC η q dq v hz] at h;simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private lemma check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d11 rfl 5;rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uBgw,uBgx,uBgy,uBgz,uBg0,uBg1,uBg2,uBg3,uBg4] at h;have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 5=(q.coeff 1^(2^9))^32:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uBN2 η q dq v hz] at h;simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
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
  .simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uBN2 η q dq v hz
 .fin_cases j
  .exact g0
  .exact g1
  .exact g2
omit dq hz in
lemma uDCU {S:Source F} {p:F[X]}(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(g:S.e.natDegree=0)(a:p.natDegree<=1):Cut S 64:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top;have d:=f.jd;have b:2^5*S.U.natDegree<=2^(6+8):=by omega
 have c:2^2*S.J.natDegree<=2^(6+8):=by omega
 change Frame S (2^9) 4096 _ _ _ at f;obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f g;let u:=linear η low7+q^(2^9);let v:=linear η high7+q;apply sparse_cut S (orbit 5 2 u v) 6 8
 .rintro (i|i)
  .exact ((ueW η low7).add ((u1C ((dq.trans a).trans (by decide : (1:ℕ)<=2))).twist 9)).twist _
  .exact ((ueW η high7).add (u1C ((dq.trans a).trans (by decide : (1:ℕ)<=2)))).twist _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= 5 by omega))).trans b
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
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
