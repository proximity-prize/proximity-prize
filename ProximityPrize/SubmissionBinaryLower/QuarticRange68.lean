import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
def m012:Table:=[(0,0,elt 0x7267c99ff0c5f4cc),(1,0,elt 0x83a224933e3497f7),(2,0,elt 0x703d6a877c8f41d0),(3,0,elt 0xe55464842da5fd6d),(4,0,elt 0xf9f07a64c49ba793),(5,0,elt 0x42efbc10536cc21e),(6,0,elt 0x7654e4c16097668a),(7,0,elt 0x224f55482d2e37d9)]
private def wm012:Table:=[(0,0,elt 0x4405ae2e1594e65d),(1,0,elt 0xff88ae6cfb2e1bcf),(2,0,elt 0x422091d058bc4e67)]
private def pm012:Table:=[(0,0,elt 0x3d083903e887ec5),(1,0,elt 0x332844182131b941),(2,0,elt 0x35415a5696141407),(3,0,elt 0x7fbcfa9c4bd025d4),(4,0,elt 0x7108c9bc03928438),(5,0,elt 0xc7f2f718fc86b21d),(6,0,elt 0xd4a183cdc23c410),(7,0,elt 0xfebdd2750ce1136b),(8,0,elt 0x11644292af2a30ca),(9,0,elt 0x54fb8f1fb8b08365)]
private theorem eqm012: times wm012 m012 = pm012:=by decide +kernel
def m123r:Table:=[(0,0,elt 0x9ab3ad936290a4ff),(1,0,elt 0x3f748f5c00dcb494),(2,0,elt 0xd172166574e085b7),(3,0,elt 0xe8bd691fb061fd79),(4,0,elt 0x49d9b635d01712b5),(5,0,elt 0x7c14bbf08f288f23),(6,0,elt 0x923e77fa86d796b6),(7,0,elt 0x535039994007e5eb)]
private def wm123r:Table:=[(0,0,elt 0x9fd7a9cc77db80ee),(1,0,elt 0x714ed432dfbfc33e),(2,0,elt 0x8b0e818a03e7eaa1)]
private def pm123r:Table:=[(0,0,elt 0xae07009aed98de29),(1,0,elt 0xb7da3ee2b2cb9ef1),(2,0,elt 0x7159fef8968f0fc9),(3,0,elt 0x9003eed070b88d52),(4,0,elt 0xdd252ada3a018cd8),(5,0,elt 0x8470a5cf3bc45c8),(6,0,elt 0x1fc8006b6489eec8),(7,0,elt 0xae7977f1bde0c9c4),(8,0,elt 0xf7457c907e1469a1),(9,0,elt 0x4565f830f56ccc1c)]
private theorem uCAd: times wm123r m123r = pm123r:=by decide +kernel
def m234rr:Table:=[(0,0,elt 0x5174d786d9988f5f),(1,0,elt 0xfcb820b38058ec42),(2,0,elt 0xcc8be5fe37b4e3eb),(3,0,elt 0xbf2dd0b89276fca9),(4,0,elt 0xcf216e6f42ef1916),(5,0,elt 0x768a28249cdd4de2),(6,0,elt 0xb7429202fa1dfee8),(7,0,elt 0x129b07af93026feb)]
private def uD1s:Table:=[(0,0,elt 0x41bad2a65282354d),(1,0,elt 0xa1ede550dc20f15b),(2,0,elt 0x1042d1ba32536a72)]
private def uBBB:Table:=[(0,0,elt 0x6af1bad5d768f944),(1,0,elt 0x55595487222971bf),(2,0,elt 0x5d59b655a5196efc),(3,0,elt 0x959ba3d2f555aceb),(4,0,elt 0x4ace8969d428194d),(5,0,elt 0xdad2b4ab1d6bbcb0),(6,0,elt 0x623162aa798e79c0),(7,0,elt 0xf7fcbe288c05fb92),(8,0,elt 0xe6213e02d13e596b),(9,0,elt 0x119e772f4ddc4f79)]
private theorem uCAe: times uD1s m234rr = uBBB:=by decide +kernel
def uAiM:Table:=[(0,0,elt 0xe1f82c01ffa72c14),(1,0,elt 0x238af49937f553bb),(2,0,elt 0xc97b340f422e9507),(3,0,elt 0xdd6b2be9ce4a1afa),(4,0,elt 0xa4892508b8258bd),(5,0,elt 0x936a7c3123ec4bfd),(6,0,elt 0x6eb26f26d20880c1),(7,0,elt 0xd657dfd76e3a2f08)]
private def uD1u:Table:=[(0,0,elt 0x5f0a956780a01543)]
private def uBBD:Table:=[(0,0,elt 0xc72639df047859a9),(1,0,elt 0xd1ab2e7db1d3560f),(2,0,elt 0x194112fba5827532),(3,0,elt 0x7a24b79ece3d046d),(4,0,elt 0xe6e36a0fedbb11ad),(5,0,elt 0x156749ef12514b65),(6,0,elt 0x70b37afdc1245318),(7,0,elt 0xa7381bac3d04213d)]
private theorem uCAi: times uD1u uAiM = uBBD:=by decide +kernel
private theorem eqsum: (join uBBD (join uBBB (join pm123r (join pm012 [])))) = [(0,0,1)]:=by decide +kernel
theorem uAd6 (hm012:atPoint η x y m012=0)
 (hm123r:atPoint η x y m123r=0)
 (hm234rr:atPoint η x y m234rr=0)
 (hm345rrr:atPoint η x y uAiM=0)
 : False:=by
 have t:=congrArg (atPoint η x y) eqsum
 rw[join_eq,<-uCAi,times_eq,hm345rrr,mul_zero,zero_add,join_eq,<-uCAe,times_eq,hm234rr,mul_zero,zero_add,join_eq,<-uCAd,times_eq,hm123r,mul_zero,zero_add,join_eq,<-eqm012,times_eq,hm012,mul_zero,zero_add,atPoint,atPoint,atPoint,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 atPoint η x y p.a*d+atPoint η x y p.b*e+atPoint η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem vanish (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0 /\ v=0 /\ w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem needed {u v w:F} (bad:¬(u=0 /\ v=0 /\ w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r) :
 atPoint η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr bad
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
private theorem okm012:minor row0 row1 row2=m012:=by decide +kernel
private theorem uCcM:minor row1 row2 row3=(twice m123r):=by decide +kernel
private theorem uCcN:minor row2 row3 row4=(twice (twice m234rr)):=by decide +kernel
private theorem uCcR:minor row3 row4 row5=(twice (twice (twice uAiM))):=by decide +kernel
theorem onlyZero (u v w:F)
 (h0:cond η x y u v w row0)
 (h1:cond η x y u v w row1)
 (h2:cond η x y u v w row2)
 (h3:cond η x y u v w row3)
 (h4:cond η x y u v w row4)
 (h5:cond η x y u v w row5)
 : u=0 /\ v=0 /\ w=0:=by
 by_contra nz
 apply uAd6 η x y
 ·have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t
  exact t
 ·have t:=needed η x y nz h1 h2 h3
  rw[uCcM,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h4
  rw[uCcN,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[uCcR,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
noncomputable abbrev I := Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I -> F[X]:=
 orbit 5 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0) + (if i=j+1 then y^(2^j) else 0)
theorem extract (q:F[X]) (dq:q.natDegree<=2) (i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[<-pow_mul,<-pow_add]
 have co (n:ℕ): (q^(2^(9+j))).coeff (n*2^(9+j)) = q.coeff n^(2^(9+j)):=by
  rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,<-Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)<=2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[<-pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet (q:F[X]) (dq:q.natDegree<=1) (j:Fin 3) (k:ℕ) (le:3<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base (q:F[X]) (dq:q.natDegree<=1) (v:I -> F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6):
 ∑ j,v j*η (dot 3 w (labels 5 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 3 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,<-ui0]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset : I -> ℕ -> F
 | .inl j,k => err x y k j.val
 | .inr _,_ => 0
def fixTerm (k:ℕ) (w:List BF64) (j:I):BF64 :=
 dot 3 w (labels 5 2 low7 high7 j) + atIndex (labels 5 2 low7 high7 j) (9+k)
theorem late (q:F[X]) (dq:q.natDegree<=1) (v:I -> F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6) (k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X] => p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,<-Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,<-mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q (show q.natDegree<=2 by omega),offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0x60b3545d0fa0453e, elt 0x5b97c47763182a81, elt 0x57ae11b595aedc48, elt 0x89ac285eb45d26d2, elt 0xabe6d8e0784ce5e9, elt 0x2475e42db56f0e73, elt 0xe50fb9e2a4a1585f]
private theorem eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0, elt 0x7f18e9ba0b7646cb, elt 0x59f74ea3ff411621, elt 0xdc53f376baa0a924, elt 0xb9b4db8075f586dd, elt 0xebd0ef484a4da6f0, elt 0x83cdba216ed5fd42, elt 0xbff00d8b39d6481b, elt 0x28a0d2f91de47e6e, elt 0x59bb4300a09c0d78]
private theorem eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0, 0, elt 0xc04208d30ac9e1f2, elt 0xf88916c7b60ea86d, elt 0x2935ef704337c28d, elt 0xa4cce3a62da5910b, elt 0xaf47b565f12e381, elt 0xd424267ce4fd7c45, elt 0xb5415614172dc7a8, elt 0x6b97f8177e3f158f, elt 0xe9ddf0e6b026155b]
private theorem eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0, 0, 0, elt 0x7045e02d52c63e32, elt 0x44d2c68f5e9b65d7, elt 0x7ade73b94b028751, elt 0xa9e633665d70adc3, elt 0x17fe07b595b3eadd, elt 0x3ea038e1788dd020, elt 0xb7bfb44bfac95eaa, elt 0xcfe5df9500d15a89, elt 0x5fdc687806160cd8]
private theorem eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0, 0, 0, 0, elt 0xd605e1b819546e74, elt 0xa0e32a2e65cb9609, elt 0xd1ee6c198764a0c1, elt 0xbb8d08dc33278d83, elt 0x5bd145195585e7fa, elt 0x655aec5120c7181b, elt 0xe385e040a7e5f2a9, elt 0x77004cad7d459aab, elt 0xac146d65da91909b]
private theorem eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[0, 0, 0, 0, 0, elt 0x6b9d10bc0849a491, elt 0xb8164c322bb86b07, elt 0x2b090f0d9f704d9b, elt 0xb4b4c37e46962c2f, elt 0xbca12b0be5be4884, elt 0xd9aafdbe1a31aa45, elt 0x586495bd4905f400, elt 0xd3961010f632ef35, elt 0xfa345bb09a6a9cb4]
private theorem eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide +kernel
private def c6:List BF64:=[elt 0x6b8b66eef6d71cca, elt 0x1bb4f7e6b9742755, elt 0xf1ab938f6a638137, elt 0x2c1160998e7186d5, elt 0xd89819d6f9e22c48, elt 0x159a480695640ab6, elt 0xcfd220e94e51fc6d, elt 0xcc1d7b1b6e954c12, elt 0x95f00abaa9ed28, elt 0x9da14644b4fe64b4, elt 0xefc628f505675bd7, elt 0x15fead9f53171910, 1]
private theorem eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide +kernel
private def c7:List BF64:=[0, elt 0x8fa597a3dc8b4b43, elt 0x58f0a3a702d50ccd, elt 0x1359beb49b70c253, elt 0x2b240e1b9c128cca, elt 0x388789c4198c7add, elt 0x5bbcc9bdb68444c8, elt 0x67547a6d39570ecb, elt 0x63245d7bd1e71cf2, elt 0x45429eed535102ec, elt 0x997df94ea5cdf4fa, elt 0x1b1165c97b8257ff, elt 0xba9010faa2cdd07, 1]
private theorem eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide +kernel
private def c8:List BF64:=[0, 0, elt 0x9651ede8ca84bc28, elt 0xadc35617ac21fd8d, elt 0x5a33b8dde01ea7b5, elt 0x2be76cb4474c4df3, elt 0x70878191d39820e1, elt 0xe8a5f06766cde030, elt 0xd887bba4c1f98b35, elt 0x8d7639a4ad3a94a8, elt 0xa0afa16bdc1f4f20, elt 0x99cb903d54cae202, elt 0x8f25b1eccb9238e, elt 0x42f5ae8b514a0712, 1]
private theorem eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide +kernel
def d0:List BF64:=[elt 0x2718369acf3cdc44, elt 0xf5f1b228861d2da8, elt 0x9932c18491918b35, elt 0xf8355e8d001a7a12, elt 0xdc7dc25d3d55827, elt 0x225cae1e5e1e0daf]
theorem uAbG: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem uAbH: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbI: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbJ: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbK: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbL: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbM: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x4957a42163d02944:=by rw[eqc6];decide +kernel
theorem uAbN: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x8613a057820cf752:=by rw[eqc7];decide +kernel
theorem uBgu: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x2b2fd16944269610:=by rw[eqc8];decide +kernel
def d1:List BF64:=[elt 0x9f89dac2d4f1911b, elt 0x289c1dea5bc508f0, elt 0x8502b2e0f37be9c3, elt 0x51b36a7f24f2b1ab, elt 0xa7ce398d17f52f5, elt 0xeeeb56026a350830]
theorem uAbW: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbX: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem uAbY: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbZ: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAba: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbb: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbc: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x3ecda15d9e5e0a45:=by rw[eqc6];decide +kernel
theorem uAbd: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x9cc1eceb5055a313:=by rw[eqc7];decide +kernel
theorem uBg5: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0xe206672c13c8d31c:=by rw[eqc8];decide +kernel
def d2:List BF64:=[elt 0xfb1ca7cbd5ab74b3, elt 0xdeca8e81ad8a7ef6, elt 0x66d975e1145f8aeb, elt 0xc6052544fa7516a, elt 0xe6e804b3030d5bf1, elt 0x4353023eed1c27cc]
theorem uAbe: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbf: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbg: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem uAbh: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbi: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbj: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbk: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x2aae7194e5710c8a:=by rw[eqc6];decide +kernel
theorem uAbl: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x7e8403eaee2298c7:=by rw[eqc7];decide +kernel
theorem uBg6: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x42fa2cb1dc735082:=by rw[eqc8];decide +kernel
def d3:List BF64:=[elt 0x24f72c46b3ae3310, elt 0x2c49c79540115b10, elt 0x6f140733dcb6f366, elt 0x5a3210902c983afe, elt 0xa0f5343b98dc3e61, elt 0x8495e5df2c2ba767]
theorem uAbm: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbn: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbo: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbp: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem uAbq: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbr: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbs: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0xf5f15e5558ec7d59:=by rw[eqc6];decide +kernel
theorem uAbt: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x3994f574d0059b09:=by rw[eqc7];decide +kernel
theorem uBg7: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x40f0c3c55d4b4351:=by rw[eqc8];decide +kernel
def d4:List BF64:=[elt 0xffd033c34d54351f, elt 0x67a07c53760a0ed3, elt 0x6be239c732abee2c, elt 0xc264b92037838399, elt 0xf2694f398e03147, elt 0xde8de4e756932bfc]
theorem uAbu: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbv: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbw: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbx: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAby: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem uAbz: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAb0: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0x7f05363a283ae44d:=by rw[eqc6];decide +kernel
theorem uAb1: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0x511761c708a4a9a3:=by rw[eqc7];decide +kernel
theorem uBg8: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0x47eefbebde9044d6:=by rw[eqc8];decide +kernel
def d5:List BF64:=[elt 0x6358249561662ec5, elt 0xba5a1f004d712ec8, elt 0xfc487f176d1650b3, elt 0x17d48b7de99f5f1, elt 0x8033b00bbce221e0, elt 0xf81e48e803e9da9e]
theorem uAb2: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAb3: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAb4: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAb5: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAb6: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAb7: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5)) = 1:=by rw[eqc5];decide +kernel
theorem uAb8: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 0xd26336e6dc0a895b:=by rw[eqc6];decide +kernel
theorem uAb9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 0xbf40ebc8abdb30a:=by rw[eqc7];decide +kernel
theorem uBg9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 0xb5b84afb444ce89e:=by rw[eqc8];decide +kernel
def d6:List BF64:=[elt 0x3bce3d4611dd2917, elt 0x9427863e0fa7b1c8, elt 0x32b06582305d6e96, elt 0xde607acbf8966ca, elt 0xde5361fec058907c, elt 0x22034393e4d06243]
theorem uAcA: fixTerm 0 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcB: fixTerm 0 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcC: fixTerm 0 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcD: fixTerm 0 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcE: fixTerm 0 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcF: fixTerm 0 d6 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcG: fixTerm 0 d6 (Sum.inr 0) = elt 0x429ffa205f7149de:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcH: fixTerm 0 d6 (Sum.inr 1) = elt 0xf6e7846a99cbb867:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhA: fixTerm 0 d6 (Sum.inr 2) = elt 0xf3233b82445a26aa:=by rw[fixTerm,eqc8];decide +kernel
def d7:List BF64:=[elt 0x685ee1df5989010, elt 0x86ac1b04ea82b307, elt 0x10c7b2ff797b7dd2, elt 0x75c43da96d4a7618, elt 0x7a054f3beb9ee554, elt 0x9e851bbec6bc545]
theorem uAcI: fixTerm 1 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcJ: fixTerm 1 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcK: fixTerm 1 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcL: fixTerm 1 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcM: fixTerm 1 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcN: fixTerm 1 d7 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcO: fixTerm 1 d7 (Sum.inr 0) = elt 0x934ce373a5b2b6fc:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcP: fixTerm 1 d7 (Sum.inr 1) = elt 0x39368351fcf8dcf:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhB: fixTerm 1 d7 (Sum.inr 2) = elt 0xab72224003727c4a:=by rw[fixTerm,eqc8];decide +kernel
def d8:List BF64:=[elt 0xdbc18fe0f78aea3e, elt 0x482ec6d99b1dbd3d, elt 0xc1f61193ec427ae, elt 0x860a803520786815, elt 0x6f8f02a6a58b7a6, elt 0xd18e457110cc0a67]
theorem uAcQ: fixTerm 2 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcR: fixTerm 2 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcS: fixTerm 2 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcT: fixTerm 2 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcU: fixTerm 2 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcV: fixTerm 2 d8 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcW: fixTerm 2 d8 (Sum.inr 0) = elt 0xbc7ac186f9477c39:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcX: fixTerm 2 d8 (Sum.inr 1) = elt 0xb06fc1e85da86bbb:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhC: fixTerm 2 d8 (Sum.inr 2) = elt 0x9140ccac0d16efd4:=by rw[fixTerm,eqc8];decide +kernel
def d9:List BF64:=[elt 0xee66cdee688459b7, elt 0xadbc7bced4dcba2e, elt 0xe7305e7c6be87ed0, elt 0x25d7aa4ab81470fd, elt 0x73db04b4126ec5c3, elt 0xb0113a5eb9a2bca6]
theorem uAcY: fixTerm 3 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcZ: fixTerm 3 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAca: fixTerm 3 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcb: fixTerm 3 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcc: fixTerm 3 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcd: fixTerm 3 d9 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAce: fixTerm 3 d9 (Sum.inr 0) = elt 0x3033c58f7d4a1fc4:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcf: fixTerm 3 d9 (Sum.inr 1) = elt 0x391f5d012e8742d3:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhD: fixTerm 3 d9 (Sum.inr 2) = elt 0xe1de39f381a51c48:=by rw[fixTerm,eqc8];decide +kernel
def d10:List BF64:=[elt 0x7cea5ff535288481, elt 0xfb20551141ae228c, elt 0x33c4b8c899a97d62, elt 0x1769d3ac2f4a3046, elt 0x4ebe753ad51d402, elt 0x29543a9aee6205]
theorem uAbO: fixTerm 4 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAbP: fixTerm 4 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAbQ: fixTerm 4 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAbR: fixTerm 4 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAbS: fixTerm 4 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAbT: fixTerm 4 d10 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAbU: fixTerm 4 d10 (Sum.inr 0) = elt 0x6f01c86b17db313b:=by rw[fixTerm,eqc6];decide +kernel
theorem uAbV: fixTerm 4 d10 (Sum.inr 1) = elt 0xf3a8e1cde49a5d08:=by rw[fixTerm,eqc7];decide +kernel
theorem uBgv: fixTerm 4 d10 (Sum.inr 2) = elt 0xe92306e930218d7d:=by rw[fixTerm,eqc8];decide +kernel
def d11:List BF64:=[0, 0, 0, 0, 0, 0]
theorem uBgw: fixTerm 5 d11 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uBgx: fixTerm 5 d11 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uBgy: fixTerm 5 d11 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uBgz: fixTerm 5 d11 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uBg0: fixTerm 5 d11 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uBg1: fixTerm 5 d11 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uBg2: fixTerm 5 d11 (Sum.inr 0) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem uBg3: fixTerm 5 d11 (Sum.inr 1) = 0:=by rw[fixTerm,eqc7];decide +kernel
theorem uBg4: fixTerm 5 d11 (Sum.inr 2) = 1:=by rw[fixTerm,eqc8];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
variable (q:F[X]) (dq:q.natDegree<=1) (v:I -> F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem uAB8: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 0x4957a42163d02944) + v (Sum.inr 1)*η (elt 0x8613a057820cf752) + v (Sum.inr 2)*η (elt 0x2b2fd16944269610):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN,uBgu] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uAB9: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 0x3ecda15d9e5e0a45) + v (Sum.inr 1)*η (elt 0x9cc1eceb5055a313) + v (Sum.inr 2)*η (elt 0xe206672c13c8d31c):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd,uBg5] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACA: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 0x2aae7194e5710c8a) + v (Sum.inr 1)*η (elt 0x7e8403eaee2298c7) + v (Sum.inr 2)*η (elt 0x42fa2cb1dc735082):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl,uBg6] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACB: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 0xf5f15e5558ec7d59) + v (Sum.inr 1)*η (elt 0x3994f574d0059b09) + v (Sum.inr 2)*η (elt 0x40f0c3c55d4b4351):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt,uBg7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACC: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 0x7f05363a283ae44d) + v (Sum.inr 1)*η (elt 0x511761c708a4a9a3) + v (Sum.inr 2)*η (elt 0x47eefbebde9044d6):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1,uBg8] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uBN2: v (Sum.inl 5)=v (Sum.inr 0)*η (elt 0xd26336e6dc0a895b) + v (Sum.inr 1)*η (elt 0xbf40ebc8abdb30a) + v (Sum.inr 2)*η (elt 0xb5b84afb444ce89e):=by
 have h:=base η q dq v hz d5 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9,uBg9] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d6 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH,uBhA] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz] at h
 simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d7 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP,uBhB] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB9 η q dq v hz] at h
 simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d8 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX,uBhC] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACA η q dq v hz] at h
 simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d9 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf,uBhD] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACB η q dq v hz] at h
 simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d10 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV,uBgv] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACC η q dq v hz] at h
 simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d11 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uBgw,uBgx,uBgy,uBgz,uBg0,uBg1,uBg2,uBg3,uBg4] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 5=(q.coeff 1^(2^9))^32:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uBN2 η q dq v hz] at h
 simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
theorem independent (ne:v≠0):False:=by
 have g:=onlyZero η _ _ _ _ _
  (check0 η q dq v hz)
  (check1 η q dq v hz)
  (check2 η q dq v hz)
  (check3 η q dq v hz)
  (check4 η q dq v hz)
  (check5 η q dq v hz)
 apply ne
 funext j
 obtain ⟨g0,g1,g2⟩:=g
 rcases j with j|j
 ·fin_cases j
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB8 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB9 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACA η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACB η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACC η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uBN2 η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
theorem uDCU {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 64:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have top1:2^5*S.U.natDegree<=2^(6+8):=by omega
 have top2:2^2*S.J.natDegree<=2^(6+8):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low7+q^(2^9)
 let v:=linear η high7+q
 apply sparse_cut S (orbit 5 2 u v) 6 8
 ·rintro (i|i)
  ·exact ((ueW η low7).add ((u1C ((dq.trans dp).trans (by decide : (1:ℕ)<=2))).twist 9)).twist _
  ·exact ((ueW η high7).add (u1C ((dq.trans dp).trans (by decide : (1:ℕ)<=2)))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= 5 by omega))).trans top1
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<= 2 by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 ·simp
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
local notation "Low" => (linear η low5)
local notation "High" => (linear η high5)
local notation "Whole" => (linear η row21)
private theorem small (w:List BF64) {p:F[X]} (hp:p.natDegree<64):
 readVec η 6 w p=0:=by
 rw[<-read_zero η 6 w]
 apply read_agree
 intro j hj _
 rw[coeff_zero]
 apply coeff_eq_zero_of_natDegree_lt
 exact hp.trans_le (show (2:ℕ)^6<=2^j from Nat.pow_le_pow_right (by decide) hj)
private theorem silent (w:List BF64) (hw:w.length=8) (p:F[X]) (n:ℕ) (hn:14<=n):
 readVec η 6 w (p^(2^n))=0:=by
 rw[<-read_zero η 6 w]
 apply read_agree
 intro j _ hj
 rw[coeff_zero]
 exact pure_coeff p n _ (Nat.not_dvd_of_pos_of_lt (by positivity)
   (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega)))
private theorem late (w:List BF64) (hw:w.length=8) {p Q:F[X]}
 (eq:Q=Low+p^128) (n:ℕ) (hn:7<=n):
 readVec η 6 w (Q^(2^n))=η (dot 6 w (shift n low5)):=by
 rw[eq,add_pow_char_pow _ _ 2 n,read_add,ujc,ui0,
   <-pow_mul,show 128*2^n=2^(7+n) by rw[pow_add];rfl,silent η w hw p _ (by omega),add_zero]
private theorem measure (w:List BF64) (hw:w.length=8) {p Q:F[X]} {d c a:F}
 (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512) (j:ℕ):
 readVec η 6 w (Q^(2^j))=η (dot 6 w (shift j row21))+
   (d^128)^(2^j)*η (dot 6 w (shift (7+j) low5))+
   (c^128)^(2^j)*η (dot 6 w (shift (8+j) low5))+
   (a^128)^(2^j)*η (dot 6 w (shift (9+j) low5)):=by
 have e:=congrArg (fun x:F[X] => readVec η 6 w (x^(2^j))) rel
 rw[e]
 simp only [add_pow_char_pow _ _ 2 j,mul_pow,<-map_pow,read_add,read_scale]
 rw[ujc,ui0,<-pow_mul Q 128 (2^j),<-pow_mul Q 256 (2^j),<-pow_mul Q 512 (2^j),
   show 128*2^j=2^(7+j) by rw[pow_add];rfl,
   show 256*2^j=2^(8+j) by rw[pow_add];rfl,
   show 512*2^j=2^(9+j) by rw[pow_add];rfl,
   late η w hw eq _ (by omega),late η w hw eq _ (by omega),late η w hw eq _ (by omega)]
private def uAh9:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b]
private theorem uCbC : ucw.sq low5=uAh9:=by decide +kernel
private theorem uBc7 : shift 1 low5=uAh9:=by
 rw[shift,shift,uCbC]
private def uAiB:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8]
private theorem uCbF : ucw.sq uAh9=uAiB:=by decide +kernel
private theorem uBc8 : shift 2 low5=uAiB:=by
 rw[shift,uBc7,uCbF]
private def uAiC:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa]
private theorem uCbG : ucw.sq uAiB=uAiC:=by decide +kernel
private theorem uBc9 : shift 3 low5=uAiC:=by
 rw[shift,uBc8,uCbG]
private def uAiD:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9]
private theorem uCbH : ucw.sq uAiC=uAiD:=by decide +kernel
private theorem uBdA : shift 4 low5=uAiD:=by
 rw[shift,uBc9,uCbH]
private def uAiE:List BF64:=[0,0,0,0,0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400]
private theorem uCbI : ucw.sq uAiD=uAiE:=by decide +kernel
private theorem uBdB : shift 5 low5=uAiE:=by
 rw[shift,uBdA,uCbI]
private def uAiF:List BF64:=[0,0,0,0,0,0,elt 0xdaf1cc2a5f16f16a,elt 0xb5855f9da3357723,elt 0x2be213db1756462e,elt 0xa6a2f7a37426c413,elt 0xe467e94f7af746fd,elt 0x6c99afaa4429a04c,elt 0xbd80dda78fbdb070]
private theorem uCbJ : ucw.sq uAiE=uAiF:=by decide +kernel
private theorem uBdC : shift 6 low5=uAiF:=by
 rw[shift,uBdB,uCbJ]
private def uAiG:List BF64:=[0,0,0,0,0,0,0,elt 0x7cfe060822717ea9,elt 0xf2a8c4bbb914d834,elt 0x6ba50d780b6469e3,elt 0xb8caa87f56d1ad28,elt 0x8f588d50acee217,elt 0xcb66d99cef01bae7,elt 0xf0388556296db89d]
private theorem uCbK : ucw.sq uAiF=uAiG:=by decide +kernel
private theorem uAaf : shift 7 low5=uAiG:=by
 rw[shift,uBdC,uCbK]
private def uAiH:List BF64:=[0,0,0,0,0,0,0,0,elt 0xc473151d1488429a,elt 0x422babd720f6b4e6,elt 0xdaf4b9bb132b95de,elt 0xa0d327abee90c41d,elt 0x68356f992c36bbe,elt 0x22e3ddda28998824,elt 0x341659784eaebcc]
private theorem uCbL : ucw.sq uAiG=uAiH:=by decide +kernel
private theorem uAag : shift 8 low5=uAiH:=by
 rw[shift,uAaf,uCbL]
private def uAiI:List BF64:=[0,0,0,0,0,0,0,0,0,elt 0x70a187370aaf5d6e,elt 0xb46c3fa5efa03ec8,elt 0x6cae02f3f0cce0a2,elt 0xf8532a773dd1abbc,elt 0x40de9073be9e448f,elt 0x682b5d312c2c69bc,elt 0x4066e45e89e88a97]
private theorem uCbM : ucw.sq uAiH=uAiI:=by decide +kernel
private theorem uAah : shift 9 low5=uAiI:=by
 rw[shift,uAag,uCbM]
private def uAiA:List BF64:=[0,0,0,0,0,0,0,0,0,0,elt 0xc742e848d0966288,elt 0xe2e49f707555fdb1,elt 0x8e76fb4c546b4368,elt 0x490fa762ee883d6,elt 0xf5532d4ecb118739,elt 0xde906ee6b82a3250,elt 0xf040899b5df5ed12]
private theorem uCbD : ucw.sq uAiI=uAiA:=by decide +kernel
private theorem uAae : shift 10 low5=uAiA:=by
 rw[shift,uAah,uCbD]
private def uA8V:List BF64:=[0,0,0,0,0,0,0,0,0,0,0,elt 0x20c6f17f0ec5f6c1,elt 0x97a0ca789578240,elt 0xd60dd29e11b3a36a,elt 0x5e28f4741a897c8,elt 0x56efaa762b7fb21c,elt 0x295adf45de1f0c9d,elt 0x1650e517928cdcf2]
private theorem uCbE : ucw.sq uAiA=uA8V:=by decide +kernel
private theorem uArj : shift 11 low5=uA8V:=by
 rw[shift,uAae,uCbE]
private def uAlT:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542,elt 0x4ba08747f0f595,elt 0x63ae1c1e35140f18,elt 0xc1d3423d1f23265b,elt 0x5d3ff7dcab1b4de7,elt 0x92b79ef5f043de09,elt 0x68263589e43c14d6,elt 0xe932096cf045c19,elt 0xd585f05b3857c37b,elt 0x56720eb4f90f0394,elt 0xeb246e9aa1ec67d1,elt 1]
private theorem uCbN : ucw.sq row21=uAlT:=by decide +kernel
private theorem uAai : shift 1 row21=uAlT:=by
 rw[shift,shift,uCbN]
private def uBFE:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64,elt 0xfb4125d2640a1059,elt 0x1014e3b1f91780d6,elt 0xd960aa0c1c251d47,elt 0x71496f73b478616f,elt 0xe82e71451691387e,elt 0x8e6aa6c48d4f06b0,elt 0x8ed0688c77bd97d4,elt 0x574fdb677d56db9d,elt 0x6fedd0b95704b8b3,elt 0xff9cc739071ff7bb,elt 0x5eb639e1cf0f8cec,elt 1]
private theorem uCbO : ucw.sq uAlT=uBFE:=by decide +kernel
private theorem uArk : shift 2 row21=uBFE:=by
 rw[shift,uAai,uCbO]
private def read0:List BF64:=[elt 0x61378ac051284f9,elt 0x8c9bbeda709d1bcd,elt 0x68e4389e394602b5,elt 0xdfe49721119c4a96,elt 0x12e42557d094bebf,elt 0xf0089a58aa933d81,elt 0xb735353cc95bd2a0,elt 0x1c5b2710f472410b]
private theorem uDGF : dot 6 read0 high5=elt 0xf56f1c29346e9a95:=by decide +kernel
private theorem uDGG : dot 6 read0 (shift 0 row21)=1:=by decide +kernel
private theorem uDGJ : dot 6 read0 (shift 1 row21)=0:=by rw[uAai];decide +kernel
private theorem uDGK : dot 6 read0 (shift 2 row21)=0:=by rw[uArk];decide +kernel
private theorem uDGL : dot 6 read0 (shift 7 low5)=0:=by rw[uAaf];decide +kernel
private theorem uDGM : dot 6 read0 (shift 8 low5)=0:=by rw[uAag];decide +kernel
private theorem uDGN : dot 6 read0 (shift 9 low5)=0:=by rw[uAah];decide +kernel
private theorem uDGH : dot 6 read0 (shift 10 low5)=0:=by rw[uAae];decide +kernel
private theorem uDGI : dot 6 read0 (shift 11 low5)=0:=by rw[uArj];decide +kernel
private theorem uCb8 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d=η (elt 0xf56f1c29346e9a95):=by
 have h:=congrArg (readVec η 6 read0) idp
 have h0:=measure η read0 (by decide) eq rel 0
 have h1:=measure η read0 (by decide) eq rel 1
 have h2:=measure η read0 (by decide) eq rel 2
 rw[small η read0 hp,read_add,read_add,read_add,ui0,read_scale,
  read_scale,read_scale,uDGF] at h
 simp only [Nat.reduceAdd,uDGG,uDGJ,uDGK,
   uDGL,uDGM,uDGN,uDGH,uDGI,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read0 (Q^2)=0 at h1
 change readVec η 6 read0 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private def read3:List BF64:=[elt 0xcb478ec32e88c3d9,elt 0xbd41e815c8522350,elt 0x4f6df88686fcedca,elt 0x2d91d7807d5429f,elt 0xe1af82f2a6c3774d,elt 0x2d27ac79b1a5e3bc,elt 0xdded8c99adab3832,elt 0x8d199fba6991ac39]
private theorem uDGO : dot 6 read3 high5=elt 0xdca0fc62a69ab1c9:=by decide +kernel
private theorem uDGP : dot 6 read3 (shift 0 row21)=0:=by decide +kernel
private theorem uDGS : dot 6 read3 (shift 1 row21)=0:=by rw[uAai];decide +kernel
private theorem uDGT : dot 6 read3 (shift 2 row21)=0:=by rw[uArk];decide +kernel
private theorem uDGU : dot 6 read3 (shift 7 low5)=1:=by rw[uAaf];decide +kernel
private theorem uDGV : dot 6 read3 (shift 8 low5)=0:=by rw[uAag];decide +kernel
private theorem uDGW : dot 6 read3 (shift 9 low5)=0:=by rw[uAah];decide +kernel
private theorem uDGQ : dot 6 read3 (shift 10 low5)=0:=by rw[uAae];decide +kernel
private theorem uDGR : dot 6 read3 (shift 11 low5)=0:=by rw[uArj];decide +kernel
private theorem uCb9 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d*d^128=η (elt 0xdca0fc62a69ab1c9):=by
 have h:=congrArg (readVec η 6 read3) idp
 have h0:=measure η read3 (by decide) eq rel 0
 have h1:=measure η read3 (by decide) eq rel 1
 have h2:=measure η read3 (by decide) eq rel 2
 rw[small η read3 hp,read_add,read_add,read_add,ui0,read_scale,
  read_scale,read_scale,uDGO] at h
 simp only [Nat.reduceAdd,uDGP,uDGS,uDGT,
   uDGU,uDGV,uDGW,uDGQ,uDGR,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read3 (Q^2)=0 at h1
 change readVec η 6 read3 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private theorem dd68 : elt 0xf56f1c29346e9a95^128=elt 0xac0eed3ac36cdd8e:=by
 have a0:elt 0xf56f1c29346e9a95^2=elt 0x3bacf535d342b8b:=by decide +kernel
 rw[show (128:ℕ)=2*64 by decide,pow_mul,a0]
 have a1:elt 0x3bacf535d342b8b^2=elt 0x1120b4bb7343eb32:=by decide +kernel
 rw[show (64:ℕ)=2*32 by decide,pow_mul,a1]
 have a2:elt 0x1120b4bb7343eb32^2=elt 0xe1e7c03e2f3b4b3:=by decide +kernel
 rw[show (32:ℕ)=2*16 by decide,pow_mul,a2]
 have a3:elt 0xe1e7c03e2f3b4b3^2=elt 0x5318491885604572:=by decide +kernel
 rw[show (16:ℕ)=2*8 by decide,pow_mul,a3]
 have a4:elt 0x5318491885604572^2=elt 0xeb6609c1a6ca08df:=by decide +kernel
 rw[show (8:ℕ)=2*4 by decide,pow_mul,a4]
 have a5:elt 0xeb6609c1a6ca08df^2=elt 0x5ea28d98069c210f:=by decide +kernel
 rw[show (4:ℕ)=2*2 by decide,pow_mul,a5]
 have a6:elt 0x5ea28d98069c210f^2=elt 0xac0eed3ac36cdd8e:=by decide +kernel
 exact a6
private theorem uCBv (L H q:F[X]) (d c a:F):
 L+(H+C d*q+C c*q^2+C a*q^4)^(2^7)=
   L+H^128+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7]
 rw[mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-map_pow,<-pow_mul q 2,<-pow_mul q 4]
 simp only [<-add_assoc]
 <;> rfl
private theorem uDHE {L H W p q:F[X]} {d c a:F}
 (eq:q=L+p^128) (idp:p=H+C d*q+C c*q^2+C a*q^4) (row:W=L+H^128):
 q=W+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[row]
 exact eq.trans ((congrArg (fun u:F[X] => L+u^128) idp).trans (uCBv L H q d c a))
theorem avoidAdditive {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):False:=by
 have row:Whole=Low+High^128:=by
  have hh:row21=plus low5 (shift 7 high5):=by decide +kernel
  rw[show (128:ℕ)=2^7 by decide,ujc,hh]
  unfold linear
  rw[lplus]
 have rel:=uDHE eq idp row
 have g:=uCb8 η hp eq rel idp
 have o:=uCb9 η hp eq rel idp
 rw[g,<-map_pow,<-map_mul] at o
 rw[dd68] at o
 exact (by decide +kernel : elt 0xf56f1c29346e9a95*elt 0xac0eed3ac36cdd8e≠elt 0xdca0fc62a69ab1c9)
   (η.injective o)
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def rowW:List BF64:=[elt 0x2ff9657b4979dbec,elt 0x1540e94b0c82d80a,elt 0x8e318052b7051268,elt 0x14f8b53b5790d0eb]
def rowT:List BF64:=[elt 0xd739d42182f09bf7,elt 0xddc17317925b9031,elt 0x9c7537967fa6c76]
private theorem splitW : ucw.sq rowV=plus (plus rowW
 (ucw.scale (elt 0xafda8de7a91fc8b1) rowU))
 (ucw.scale (elt 0xd2004aa7ddbdf4eb) rowV):=by decide +kernel
private theorem splitT : rowZ=plus rowT (ucw.scale (elt 0xc39bd0bd0028e8f3) rowW):=by decide +kernel
structure Tail {l y:F[X]} (s:Basis l y) where
 w : F[X]
 t : F[X]
 a : F
 b : F
 c : F
 dw : w.natDegree=8
 dt : t.natDegree=4
 mid : s.v^2=w+C a*s.u+C b*s.v
 top : s.z=t+C c*w
def tail (η:BF64 →+* F):Tail (basis η) where
 w:=linear η rowW
 t:=linear η rowT
 a:=η (elt 0xafda8de7a91fc8b1)
 b:=η (elt 0xd2004aa7ddbdf4eb)
 c:=η (elt 0xc39bd0bd0028e8f3)
 dw:=udv η rowW 3 (by decide) (by decide +kernel)
 dt:=udv η rowT 2 (by decide) (by decide +kernel)
 mid:=by
  change (linear η rowV)^2=_
  unfold linear
  rw[<-lsq,splitW,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  change linear η rowZ=_
  unfold linear
  rw[splitT,lplus,lscale]
  rfl
def fourth (a b c d e x z:F[X]):F[X]:=
 a*x^4+b*x^3*z+c*x^2*z^2+d*x*z^3+e*z^4
variable {l y:F[X]} (s:Basis l y)
def Small (n:F[X]):Prop:=∃a b:F[X],L2 s a /\ Flat b /\ n=a+b*s.v
theorem small3 {n:F[X]} (hn:Small s n):L3 s n:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 exact ⟨a,b,ha,(close1 l).lift (flatClosed.lift hb l) s.u,rfl⟩
variable [PerfectRing F 2]
theorem lfour : l^4=s.v+C s.b*l+C s.c*s.u+(C s.a)^2*l^2+(s.q^128)^2:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,s.low,
  add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,s.mid,s.low]
 <;> ring
theorem fourthSmall {a b c d e:F[X]}
 (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d) (he:Flat e):
 Small s (fourth a b c d e l 1):=by
 have h1:=close1 l
 have h2:=close2 s
 have p:L2 s (a*l):=firstL s (flatClosed.lift ha l)
 have q:L2 s (a*s.u):=h1.times (flatClosed.lift ha l) s.u
 have r:L2 s (a*l^2):=firstSquare s (flatClosed.lift ha l)
 have k:L2 s (a*(s.q^128)^2):=h1.lift
  (flatClosed.lift (flatClosed.sc ha ⟨s.q^2,by rw[<-pow_mul,<-pow_mul]⟩) l) s.u
 have g:=h2.add (h2.add (h2.add (h2.add (h2.scale p s.b) (h2.scale q s.c))
  (h2.scale r (s.a^2))) k) (cubeLayer s hb hc hd he)
 refine ⟨_,a,g,ha,?_⟩
 unfold fourth cube
 rw[lfour s,map_pow]
 ring
variable (r:Tail s)
abbrev L4 {l y:F[X]} {s:Basis l y} (r:Tail s):F[X]->Prop:=Layer (L3 s) r.w
theorem close4 : Closed (L4 r):=(close3 s).layer r.w
theorem uBN4 : Spaced (L4 r) 8:=Spaced.down (d:=8) (by decide) (uAXO s) r.w r.dw
theorem thirdL {n:F[X]} (hn:Small s n):L3 s (n*l):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v l]
 exact (close3 s).add (secondL s ha) ((close2 s).times
   ((close1 l).lift (flatClosed.times hb l) s.u) s.v)
theorem thirdU {n:F[X]} (hn:Small s n):L3 s (n*s.u):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v s.u]
 exact (close3 s).add (secondU s ha) ((close2 s).times
   ((close1 l).times (flatClosed.lift hb l) s.u) s.v)
theorem thirdV {n:F[X]} (hn:Small s n):L4 r (n*s.v):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 have h2:=close2 s
 have h3:=close3 s
 have h4:=close4 s r
 have fb:L2 s b:=(close1 l).lift (flatClosed.lift hb l) s.u
 rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift fb s.v) r.w)
   (h3.lift (h3.scale (secondU s fb) r.a) r.w))
   (h3.lift (h3.scale (h2.times fb s.v) r.b) r.w))
theorem uDLN {n u:F[X]} (hn:Small s n) (hu:Small s u):
 ∃b:F[X],L4 r b /\ y*n+u=r.t*n+b:=by
 have h3:=close3 s
 have h4:=close4 s r
 refine ⟨_,h4.add (h4.add (h4.add (h4.add
  (h3.lift (h3.scale (thirdL s hn) s.d) r.w)
  (h3.lift (h3.scale (thirdU s hn) s.e) r.w))
  (h4.scale (thirdV s r hn) s.g))
  (h4.scale (h3.times (small3 s hn) r.w) r.c))
  (h3.lift (small3 s hu) r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
theorem jump4 {n u p e:F[X]} (hn:Small s n) (hu:Small s u)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+u)):
 ∃i:ℕ, p.natDegree=e.natDegree+4*i /\ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=uDLN s r hn hu
 have tn:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul tn nn,r.dt]
 have dn:16∣n.natDegree:=uAXO s (small3 s hn)
 have db:8∣b.natDegree:=uBN4 s r hb
 have ne:(r.t*n).natDegree≠b.natDegree:=by omega
 have step:4∣(r.t*n+b).natDegree /\ 4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact ⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {l y:F[X]}
private theorem block {a b:F[X]} (fa:Flat a) (db:b.natDegree<128)
 {m i:ℕ} (hm:128∣m) (hi:i<128):
 (a*b).coeff (m+i)=a.coeff m*b.coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (m,i)]
 ·rintro ⟨u,v⟩ mem ne
  have eq:u+v=m+i:=Finset.mem_antidiagonal.mp mem
  change a.coeff u*b.coeff v=0
  by_cases nc:a.coeff u=0
  ·rw[nc,zero_mul]
  by_cases nd:b.coeff v=0
  ·rw[nd,mul_zero]
  have dv:=le_natDegree_of_ne_zero nd
  obtain ⟨q,rfl⟩:=fa
  obtain ⟨j,hj,_⟩:=uiL q 7 u nc
  norm_num at hj
  apply False.elim
  apply ne
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)
 ·intro miss
  exact False.elim (miss (Finset.mem_antidiagonal.mpr rfl))
private theorem slice {N x a b c d e r s t u v:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fe:Flat e)
 (hx:x.natDegree<128) (hr:r.natDegree<128) (hs:s.natDegree<128)
 (ht:t.natDegree<128) (hu:u.natDegree<128) (hv:v.natDegree<128)
 (rel:N*x=a*r+b*s+c*t+d*u+e*v) {m:ℕ} (hm:128∣m):
 C (N.coeff m)*x=C (a.coeff m)*r+C (b.coeff m)*s+C (c.coeff m)*t+
   C (d.coeff m)*u+C (e.coeff m)*v:=by
 ext i
 simp only [coeff_add,coeff_C_mul]
 by_cases hi:i<128
 ·have h:=congrArg (fun z:F[X] => z.coeff (m+i)) rel
  rw[block fN hx hm hi,coeff_add,coeff_add,coeff_add,coeff_add,
    block fa hr hm hi,block fb hs hm hi,block fc ht hm hi,block fd hu hm hi,block fe hv hm hi] at h
  exact h
 rw[coeff_eq_zero_of_natDegree_lt (by omega:x.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:r.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:s.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:t.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:u.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:v.natDegree < i)]
 ring
def linearPart (s:Basis l y) (a b c d e:F[X]) :=
 a*s.v+b*(l*s.u)+c*s.u+d*l+e
variable (s:Basis l y)
theorem constantRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A B D E G:F,p=e*(y+linearPart s (C A) (C B) (C D) (C E) (C G)):=by
 have dl:=s.dl
 have du:=s.du
 have dv:=s.dv
 have hh:N*(p-e*y)=a*(e*s.v)+b*(e*(l*s.u))+c*(e*s.u)+d*(e*l)+g*e:=by
  unfold linearPart at rel
  linear_combination rel
 have dg:(l*s.u).natDegree<=96:=natDegree_mul_le.trans (by omega)
 have de:(e*y).natDegree<=65:=natDegree_mul_le.trans (by omega)
 have dx:(p-e*y).natDegree<128:=(natDegree_sub_le p (e*y)).trans_lt (by omega)
 have dv1:(e*s.v).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv2:(e*(l*s.u)).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv3:(e*s.u).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv4:(e*l).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 let m:=N.natDegree
 let z:=N.coeff m
 have zn:z≠0:=leadingCoeff_ne_zero.mpr nn
 have step:=slice fN fa fb fc fd fg
  dx dv1 dv2 dv3 dv4 (by omega) hh (flatSpaced fN)
 refine ⟨z⁻¹*a.coeff m,z⁻¹*b.coeff m,z⁻¹*c.coeff m,z⁻¹*d.coeff m,z⁻¹*g.coeff m,?_⟩
 have nz:C z⁻¹*C z=(1:F[X]):=by rw[<-map_mul,inv_mul_cancel₀ zn,map_one]
 change C z*(p-e*y)=C (a.coeff m)*(e*s.v)+C (b.coeff m)*(e*(l*s.u))+
   C (c.coeff m)*(e*s.u)+C (d.coeff m)*(e*l)+C (g.coeff m)*e at step
 unfold linearPart
 simp only [map_mul]
 linear_combination C z⁻¹*step-(p-e*y)*nz
private theorem isolate {P:F[X]->Prop} {k:ℕ} (hk:0<k) (hp:Spaced P (2*k))
 {r u v:F[X]} (du:u.natDegree=k) (hr:P r) (hv:P v)
 (eq:r+v*u=0):r=0 /\ v=0:=by
 by_cases z:v=0
 ·exact ⟨by simpa [z] using eq,z⟩
 have un:u≠0:=by intro hz;rw[hz,natDegree_zero]at du;omega
 have h:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_neg,natDegree_mul z un,du] at h
 obtain ⟨x,hx⟩:=hp hr
 obtain ⟨y,hy⟩:=hp hv
 have e:k*(2*x)=k*(2*y+1):=by
  rw[hx,hy] at h
  linear_combination h
 have:=Nat.eq_of_mul_eq_mul_left hk e
 omega
theorem uniqueRows {a b c d e:F[X]}
 (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fe:Flat e)
 (eq:linearPart s a b c d e=0):a=0 /\ b=0 /\ c=0 /\ d=0 /\ e=0:=by
 have h1:=close1 l
 have sz:Spaced (L1 l) 64:=Spaced.down (d:=64) (by decide) flatSpaced l s.dl
 have u:L1 l (e+d*l):=⟨_,_,fe,fd,rfl⟩
 have v:L1 l (c+b*l):=⟨_,_,fc,fb,rfl⟩
 have w:L2 s (e+d*l+(c+b*l)*s.u):=⟨_,_,u,v,rfl⟩
 have z:L2 s a:=h1.lift (flatClosed.lift fa l) s.u
 have h:e+d*l+(c+b*l)*s.u+a*s.v=0:=by
  unfold linearPart at eq
  linear_combination eq
 obtain ⟨m,za⟩:=isolate (k:=16) (by decide) (uAmG s) s.dv w z h
 obtain ⟨i,j⟩:=isolate (k:=32) (by decide) sz s.du u v m
 obtain ⟨ze,zd⟩:=isolate (k:=64) (by decide) flatSpaced s.dl fe fd i
 obtain ⟨zc,zb⟩:=isolate (k:=64) (by decide) flatSpaced s.dl fc fb j
 exact ⟨za,zb,zc,zd,ze⟩
variable [PerfectRing F 2]
private theorem diffFlat {x z:F[X]} (fx:Flat x) (fz:Flat z) (c:F):Flat (x-C c*z):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact flatClosed.add fx (flatClosed.scale fz c)
theorem forceRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A D E G:F, a=C A*N /\ b=0 /\ c=C D*N /\ d=C E*N /\ g=C G*N /\
  p=e*(y+linearPart s (C A) 0 (C D) (C E) (C G)):=by
 obtain ⟨A,B,D,E,G,h⟩:=constantRows s fN fa fb fc fd fg nn dy pd ed rel
 have u:linearPart s a b c d g=linearPart s (C A) (C B) (C D) (C E) (C G)*N:=by
  apply mul_left_cancel₀ en
  linear_combination N*h-rel
 have w:linearPart s (a-C A*N) (b-C B*N) (c-C D*N) (d-C E*N) (g-C G*N)=0:=by
  unfold linearPart at u ⊢
  linear_combination u
 obtain ⟨z1,z2,z3,z4,z5⟩:=uniqueRows s (diffFlat fa fN A) (diffFlat fb fN B)
  (diffFlat fc fN D) (diffFlat fd fN E) (diffFlat fg fN G) w
 have bz:B=0:=by
  by_contra nb
  have ln:l≠0:=by intro ne;have:=s.dl;rw[ne,natDegree_zero] at this;omega
  have un:s.u≠0:=by intro ne;have:=s.du;rw[ne,natDegree_zero] at this;omega
  let r:=y+C A*s.v+C D*s.u+C E*l+C G
  have dr:r.natDegree<=64:=by
   unfold r
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ (by simp)
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans s.dl.le)
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans (by rw[s.du];decide))
   exact (natDegree_add_le _ _).trans (max_le dy.le ((natDegree_C_mul_le _ _).trans (by rw[s.dv];decide)))
  have br:(C B*(l*s.u)).natDegree=96:=by
   rw[natDegree_mul (C_ne_zero.mpr nb) (mul_ne_zero ln un),natDegree_C,
    natDegree_mul ln un,s.dl,s.du]
  have bound:(r+C B*(l*s.u)).natDegree=96:=
   (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans br
  have pos:r+C B*(l*s.u)≠0:=by intro j;rw[j,natDegree_zero] at bound;omega
  have hh:p=e*(r+C B*(l*s.u)):=by
   unfold r
   unfold linearPart at h
   linear_combination h
  rw[hh,natDegree_mul en pos,bound] at pd
  omega
 rw[bz,map_zero] at h z2
 rw[zero_mul,sub_zero] at z2
 exact ⟨A,D,E,G,sub_eq_zero.mp z1,z2,sub_eq_zero.mp z3,sub_eq_zero.mp z4,sub_eq_zero.mp z5,h⟩
private def k2 (a b c:F[X]):F[X]:=c+b*C s.a+a*(C s.a)^2
private def k1 (a b c d:F[X]):F[X]:=d+a*C s.b+b*s.q^128+k2 s a b c*C s.a
private def k0 (a b c g:F[X]):F[X]:=g+a*(s.q^128)^2+k2 s a b c*s.q^128
theorem fourthLinear (a b c d g:F[X]):
 fourth a b c d g l 1=
  linearPart s a b (k2 s a b c+a*C s.c) (k1 s a b c d) (k0 s a b c g):=by
 unfold fourth linearPart k1 k0 k2
 linear_combination a*lfour s+(b*l+c+b*C s.a+a*(C s.a)^2)*s.low
private theorem flatRight {a:F[X]} (ha:Flat a) (b:F):Flat (a*C b):=by
 rw[mul_comm]
 exact flatClosed.scale ha b
include s in
theorem leadingRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+fourth a b c d g l 1)):
 ∃A D E:F, a=C A*N /\ b=0 /\ c=C D*N /\ d=C E*N /\ ∃P:F[X],p=e*P:=by
 rw[fourthLinear s] at rel
 have fq:Flat (s.q^128):=⟨_,rfl⟩
 have fw:Flat (k2 s a b c):=by
  unfold k2
  rw[<-map_pow]
  exact flatClosed.add (flatClosed.add fc (flatRight fb s.a)) (flatRight fa (s.a^2))
 have fd₂:=flatClosed.add fw (flatRight fa s.c)
 have fd₁:Flat (k1 s a b c d):=flatClosed.add
  (flatClosed.add (flatClosed.add fd (flatRight fa s.b)) (flatClosed.sc fb fq)) (flatRight fw s.a)
 have fd₀:Flat (k0 s a b c g):=by
  unfold k0
  rw[_root_.sq]
  exact flatClosed.add (flatClosed.add fg (flatClosed.sc fa (flatClosed.sc fq fq)))
    (flatClosed.sc fw fq)
 obtain ⟨A,D,E,G,za,zb,zc,zd,_,jp⟩:=
  forceRows s fN fa fb fd₂ fd₁ fd₀ nn en dy pd ed rel
 refine ⟨A,D-A*s.c-A*s.a^2,E-A*s.b-(D-A*s.c)*s.a,za,zb,?_,?_,_,jp⟩
 ·unfold k2 at zc
  simp only [map_sub,map_mul,map_pow]
  linear_combination zc-(C s.c+(C s.a)^2)*za-C s.a*zb
 ·unfold k1 at zd
  simp only [map_sub,map_mul]
  linear_combination zd-C s.a*zc-(C s.b-C s.c*C s.a)*za-s.q^128*zb
theorem uCbU (η:BF64 →+* F) {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (link:p*N=e*(linear η base52*N+fourth a b c d g (linear η low5) 1))
 (top:N*(e^128)^4*(linear η top52)^128+fourth a b c d g (p^128) (e^128)=0):
 False:=by
 let l:=linear η low5
 let y:=linear η base52
 let h:=linear η top52
 obtain ⟨A,D,E,za,zb,zc,zd,P,jp⟩:=
  leadingRows (basis η) fN fa fb fc fd fg nn en
   (udv η base52 6 (by decide) (by decide +kernel)) pd ed link
 have small:P.natDegree<64:=by
  by_cases z:P=0
  ·rw[z,natDegree_zero];decide
  rw[jp,natDegree_mul en z] at pd
  omega
 have z1:P*N=y*N+fourth a b c d g l 1:=by
  apply mul_left_cancel₀ en
  rw[<-mul_assoc,<-jp]
  exact link
 have z2:N*h^128+fourth a b c d g (P^128) 1=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 128 en))
  rw[jp,mul_pow] at top
  rw[mul_zero]
  unfold h fourth
  unfold fourth at top
  linear_combination top
 refine avoidAdditive η (Q:=l+P^128) (d:=E) (c:=D) (a:=A) small rfl ?_
 rw[ukN.split]
 change P=y+h^128+C E*(l+P^128)+C D*(l+P^128)^2+C A*(l+P^128)^4
 have zz:N*h^128=fourth a b c d g (P^128) 1:=
  (eq_neg_of_add_eq_zero_left z2).trans (CharTwo.neg_eq _)
 rw[za,zb,zc,zd] at z1 zz
 have ex2:(l+P^128)^2=l^2+(P^128)^2:=add_pow_char_pow _ _ 2 1
 have ex4:(l+P^128)^4=l^4+(P^128)^4:=add_pow_char_pow _ _ 2 2
 rw[ex2,ex4]
 apply mul_left_cancel₀ nn
 unfold fourth at z1 zz
 linear_combination z1-zz-(C E*P^128+C D*(P^128)^2+C A*(P^128)^4)*CharTwo.add_self_eq_zero N
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private theorem single {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1600<y.natDegree) (da:a.natDegree<=1600) (k:ℕ) (e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem separate {b0 b1 b2 b3 b4 b5 b6 b7 b8 x y:F[X]} (cp:IsCoprime y x) (dy:1600<y.natDegree)
 (db0:b0.natDegree<=1600)
 (db1:b1.natDegree<=1600)
 (db2:b2.natDegree<=1600)
 (db3:b3.natDegree<=1600)
 (db4:b4.natDegree<=1600)
 (db5:b5.natDegree<=1600)
 (db6:b6.natDegree<=1600)
 (db7:b7.natDegree<=1600)
 (db8:b8.natDegree<=1600)
 (eq:b0*x^8+b1*x^7*y+b2*x^6*y^2+b3*x^5*y^3+b4*x^4*y^4+b5*x^3*y^5+b6*x^2*y^6+b7*x*y^7+b8*y^8=0):
 b0=0/\b1=0/\b2=0/\b3=0/\b4=0/\b5=0/\b6=0/\b7=0/\b8=0:=by
 obtain ⟨zb0,z⟩:=single (r:=b1*x^7+b2*x^6*y+b3*x^5*y^2+b4*x^4*y^3+b5*x^3*y^4+b6*x^2*y^5+b7*x*y^6+b8*y^7) cp dy db0 8 (by linear_combination eq)
 obtain ⟨zb1,z⟩:=single (r:=b2*x^6+b3*x^5*y+b4*x^4*y^2+b5*x^3*y^3+b6*x^2*y^4+b7*x*y^5+b8*y^6) cp dy db1 7 (by linear_combination z)
 obtain ⟨zb2,z⟩:=single (r:=b3*x^5+b4*x^4*y+b5*x^3*y^2+b6*x^2*y^3+b7*x*y^4+b8*y^5) cp dy db2 6 (by linear_combination z)
 obtain ⟨zb3,z⟩:=single (r:=b4*x^4+b5*x^3*y+b6*x^2*y^2+b7*x*y^3+b8*y^4) cp dy db3 5 (by linear_combination z)
 obtain ⟨zb4,z⟩:=single (r:=b5*x^3+b6*x^2*y+b7*x*y^2+b8*y^3) cp dy db4 4 (by linear_combination z)
 obtain ⟨zb5,z⟩:=single (r:=b6*x^2+b7*x*y+b8*y^2) cp dy db5 3 (by linear_combination z)
 obtain ⟨zb6,z⟩:=single (r:=b7*x+b8*y) cp dy db6 2 (by linear_combination z)
 obtain ⟨zb7,z⟩:=single (r:=b8) cp dy db7 1 (by linear_combination z)
 exact ⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,z⟩
theorem uDc7 {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 x y:F[X]} (cp:IsCoprime y x) (high:1600<max x.natDegree y.natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (da0:a0.natDegree<=800)
 (da1:a1.natDegree<=800)
 (da2:a2.natDegree<=800)
 (da3:a3.natDegree<=800)
 (da4:a4.natDegree<=800)
 (db0:b0.natDegree<=800)
 (db1:b1.natDegree<=800)
 (db2:b2.natDegree<=800)
 (db3:b3.natDegree<=800)
 (db4:b4.natDegree<=800)
 (eq:fourth A0 A1 A2 A3 A4 x y*fourth b0 b1 b2 b3 b4 x y=fourth B0 B1 B2 B3 B4 x y*fourth a0 a1 a2 a3 a4 x y) (l:F[X]):
 fourth A0 A1 A2 A3 A4 l 1*fourth b0 b1 b2 b3 b4 l 1=fourth B0 B1 B2 B3 B4 l 1*fourth a0 a1 a2 a3 a4 l 1:=by
 unfold fourth at *
 let q0:=(A0*b0)-(B0*a0)
 have h0:q0.natDegree<=1600:=by
  unfold q0
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db0)) (natDegree_mul_le.trans (Nat.add_le_add dB0 da0)))
 let q1:=(A0*b1+A1*b0)-(B0*a1+B1*a0)
 have h1:q1.natDegree<=1600:=by
  unfold q1
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db1)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db0)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da1)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da0)))))
 let q2:=(A0*b2+A1*b1+A2*b0)-(B0*a2+B1*a1+B2*a0)
 have h2:q2.natDegree<=1600:=by
  unfold q2
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db2)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da2)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da0)))))
 let q3:=(A0*b3+A1*b2+A2*b1+A3*b0)-(B0*a3+B1*a2+B2*a1+B3*a0)
 have h3:q3.natDegree<=1600:=by
  unfold q3
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db3)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da3)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da0)))))
 let q4:=(A0*b4+A1*b3+A2*b2+A3*b1+A4*b0)-(B0*a4+B1*a3+B2*a2+B3*a1+B4*a0)
 have h4:q4.natDegree<=1600:=by
  unfold q4
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da0)))))
 let q5:=(A1*b4+A2*b3+A3*b2+A4*b1)-(B1*a4+B2*a3+B3*a2+B4*a1)
 have h5:q5.natDegree<=1600:=by
  unfold q5
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA1 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA2 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db1)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB1 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB2 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da1)))))
 let q6:=(A2*b4+A3*b3+A4*b2)-(B2*a4+B3*a3+B4*a2)
 have h6:q6.natDegree<=1600:=by
  unfold q6
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA2 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA3 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db2)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB2 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB3 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da2)))))
 let q7:=(A3*b4+A4*b3)-(B3*a4+B4*a3)
 have h7:q7.natDegree<=1600:=by
  unfold q7
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA3 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA4 db3)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB3 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da3)))))
 let q8:=(A4*b4)-(B4*a4)
 have h8:q8.natDegree<=1600:=by
  unfold q8
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA4 db4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da4)))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0:=by
  rcases lt_max_iff.mp high with u|u
  ·obtain ⟨z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold q0 q1 q2 q3 q4 q5 q6 q7 q8
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 unfold q5 at z5
 unfold q6 at z6
 unfold q7 at z7
 unfold q8 at z8
 linear_combination l^8*z0+l^7*z1+l^6*z2+l^5*z3+l^4*z4+l^3*z5+l^2*z6+l*z7+z8
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
theorem upO (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
theorem uoY [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
theorem uBDj (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private theorem pickIndex {a0 a1 a2 a3 a4 l:F[X]} (live:fourth a0 a1 a2 a3 a4 l 1≠0):
 ∃i:ℕ,fourth (residue 128 i a0) (residue 128 i a1) (residue 128 i a2) (residue 128 i a3) (residue 128 i a4) l 1≠0:=by
 by_contra! h
 apply live
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold fourth at eq ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,uBDj] at eq
 exact eq
private theorem project {A0 A1 A2 A3 A4 a0 a1 a2 a3 a4:F[X]} {i:ℕ} (p e:F[X])
 (ea0:residue 128 i A0=Polynomial.X^i*a0^128)
 (ea1:residue 128 i A1=Polynomial.X^i*a1^128)
 (ea2:residue 128 i A2=Polynomial.X^i*a2^128)
 (ea3:residue 128 i A3=Polynomial.X^i*a3^128)
 (ea4:residue 128 i A4=Polynomial.X^i*a4^128):
 residue 128 i (fourth A0 A1 A2 A3 A4 (p^128) (e^128))=
  Polynomial.X^i*fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128):=by
 have t2 (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t3 (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t4 (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold fourth
 rw[residue_add,residue_add,residue_add,residue_add,t2 p,t2 e,t3 p,t3 e,t4 p,t4 e,upO,upO,upO,upO,upO,upO,upO,upO,ea0,ea1,ea2,ea3,ea4]
 ring
theorem uDAS [PerfectRing F 2] (η:BF64 →+* F) {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (live:fourth A0 A1 A2 A3 A4 (linear η low5) 1≠0)
 (eq:fourth A0 A1 A2 A3 A4 (p^128) (e^128)*(linear η top52)^128+
  fourth B0 B1 B2 B3 B4 (p^128) (e^128)=0)
 (mix:p*fourth A0 A1 A2 A3 A4 (linear η low5) 1=e*(linear η base52*fourth A0 A1 A2 A3 A4 (linear η low5) 1+
  fourth B0 B1 B2 B3 B4 (linear η low5) 1)):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i) /\
 (p.natDegree<=33 -> e.natDegree<=1 -> A0=0 -> A1=0 -> A2=0 -> A3=0 -> False):=by
 let l:=linear η low5
 let y:=linear η base52
 let h:=linear η top52
 obtain ⟨i,hi⟩:=pickIndex live
 obtain ⟨a0,ea0,da0⟩:=uoY i A0
 obtain ⟨a1,ea1,da1⟩:=uoY i A1
 obtain ⟨a2,ea2,da2⟩:=uoY i A2
 obtain ⟨a3,ea3,da3⟩:=uoY i A3
 obtain ⟨a4,ea4,da4⟩:=uoY i A4
 obtain ⟨b0,eb0,db0⟩:=uoY i B0
 obtain ⟨b1,eb1,db1⟩:=uoY i B1
 obtain ⟨b2,eb2,db2⟩:=uoY i B2
 obtain ⟨b3,eb3,db3⟩:=uoY i B3
 obtain ⟨b4,eb4,db4⟩:=uoY i B4
 let M:=fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128)
 let T:=fourth (b0^128) (b1^128) (b2^128) (b3^128) (b4^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea0,ea1,ea2,ea3,ea4] at hi
  intro hz
  apply hi
  unfold M fourth at hz
  unfold fourth
  unfold l at hz
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,project _ _ ea0 ea1 ea2 ea3 ea4,project _ _ eb0 eb1 eb2 eb3 eb4,
    rz,mul_assoc,<-mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have pe:fourth A0 A1 A2 A3 A4 l 1*T l 1=fourth B0 B1 B2 B3 B4 l 1*M l 1:=by
  unfold M T
  apply uDc7 cp top dA0 dA1 dA2 dA3 dA4 dB0 dB1 dB2 dB3 dB4
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T h at up
  linear_combination fourth A0 A1 A2 A3 A4 (p^128) (e^128)*up-
    fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ live
  change fourth A0 A1 A2 A3 A4 l 1*_= fourth A0 A1 A2 A3 A4 l 1*_
  unfold l at pe ⊢
  unfold y
  linear_combination M (linear η low5) 1*mix-e*pe
 refine ⟨jump4 (basis η) (tail η) (fourthSmall (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩)
  (fourthSmall (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩) mn en link,?_⟩
 intro pd ed z0 z1 z2 z3
 have t0:a0^128=0:=by
  rw[z0] at ea0
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea0
  exact (mul_eq_zero.mp ea0.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t1:a1^128=0:=by
  rw[z1] at ea1
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea1
  exact (mul_eq_zero.mp ea1.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t2:a2^128=0:=by
  rw[z2] at ea2
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea2
  exact (mul_eq_zero.mp ea2.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t3:a3^128=0:=by
  rw[z3] at ea3
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea3
  exact (mul_eq_zero.mp ea3.symm).resolve_left (pow_ne_zero i X_ne_zero)
 unfold M fourth at mn
 unfold M at link up
 have vanish (x y:F[X]):fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) x y=a4^128*y^4:=by
  unfold fourth;rw[t0,t1,t2,t3];ring
 rw[vanish,one_pow,mul_one] at link
 rw[vanish] at up
 rw[t0,t1,t2,t3] at mn
 have n4:a4^128≠0:=by intro z;apply mn;rw[z];ring
 exact uCbU η ⟨a4,rfl⟩ ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ n4 en pd ed link up
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 6500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem trans4 (a b c d g l x z:F[X]):
 fourth a b c d g (l*z+x) z=
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) x z:=by
 have sq:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have qq:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,CharTwo.add_sq,pow_mul,pow_mul]
 unfold fourth
 rw[qq,pow_succ (l*z+x) 2,sq]
 ring
private theorem back4 (a b c d g l:F[X]):
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1=g:=by
 have s:=trans4 a b c d g l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [fourth,zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private theorem along4 (a b c d g u v w r t x z y:F[X]):
 fourth (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) x z=
 y*fourth a b c d g x z+fourth u v w r t x z:=by
 unfold fourth
 ring
private theorem dims4 {a b c d g l:F[X]} (dl:l.natDegree=64)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297):
 a.natDegree<=553 /\ b.natDegree<=553 /\ (b*l+c).natDegree<=553 /\
 (b*l^2+d).natDegree<=553 /\ (fourth a b c d g l 1).natDegree<=553:=by
 have dl2:(l^2).natDegree=128:=by rw[natDegree_pow,dl]
 have dl3:(l^3).natDegree=192:=by rw[natDegree_pow,dl]
 have dl4:(l^4).natDegree=256:=by rw[natDegree_pow,dl]
 refine ⟨by omega,by omega,?_,?_,?_⟩
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[fourth,one_pow,mul_one]
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
theorem uDjZ [PerfectRing F 2] (η:BF64 →+* F)
 {a b c d g u v w r t p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (du:u.natDegree<=297) (dv:v.natDegree<=297) (dw:w.natDegree<=297)
 (dr:r.natDegree<=297) (dt:t.natDegree<=297)
 (live:g≠0)
 (eq:linear η high5*fourth a b c d g (linear η low5*e^128+p^128) (e^128)+
  fourth u v w r t (linear η low5*e^128+p^128) (e^128)=0)
 (mix:p*g=e*t):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i) /\
 (p.natDegree<=33 -> e.natDegree<=1 -> a=0 -> b=0 -> c=0 -> d=0 -> False):=by
 let l:=linear η low5
 let y:=linear η base52
 let s:=basis η
 have d1:=dims4 s.dl da db dc dd dg
 have d2:=dims4 s.dl du dv dw dr dt
 have bound {m n:F[X]} (hm:m.natDegree<=553) (hn:n.natDegree<=553):
   (y*m+n).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have live':fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1≠0:=by rwa[back4]
 have aux:=uDAS η en cp top
   (d1.1.trans (by decide)) (d1.2.1.trans (by decide)) (d1.2.2.1.trans (by decide))
   (d1.2.2.2.1.trans (by decide)) (d1.2.2.2.2.trans (by decide))
   (bound d1.1 d2.1) (bound d1.2.1 d2.2.1) (bound d1.2.2.1 d2.2.2.1)
   (bound d1.2.2.2.1 d2.2.2.2.1) (bound d1.2.2.2.2 d2.2.2.2.2) live'
 specialize aux (by
  rw[ukN.split η,trans4,trans4 u v w r t] at eq
  rw[along4]
  unfold y
  linear_combination eq) (by
  rw[along4,back4,back4]
  unfold y
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact mix)
 refine ⟨aux.1,?_⟩
 intro pd ed za zb zc zd
 exact aux.2 pd ed za zb (by simp[zb,zc]) (by simp[zb,zd])
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def band (d s n:ℕ) (x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n /\ c<=297 /\ x.natDegree=d+i*s+c
private theorem top {d s n:ℕ} (hs:297<s) {a b:F[X]}
 (ha:a=0\/∃c:ℕ,c<=297/\a.natDegree=d+(n+1)*s+c)
 (hb:band d s n b):band d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 ·rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩
open J65
private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (e:a*u+b*v=0):a=0/\b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private theorem u1A {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (eq:form65 a b c u v=0):a=0/\b=0/\c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩
theorem uABy {a b c d u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (dc:c.natDegree<=297) (dd:d.natDegree<=297)
 (eq:cube a b c d u v=0):a=0/\b=0/\c=0/\d=0:=by
 unfold cube at eq
 have div:u∣d:=(cp.pow_right (n:=3)).dvd_of_dvd_mul_right
  ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination eq⟩
 have dz:d=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dd)
 have e:form65 a b c u v=0:=by
  apply mul_right_cancel₀ un
  unfold form65
  rw[dz] at eq
  linear_combination eq
 obtain ⟨aa,bb,cc⟩:=u1A un cp du db dc e
 exact ⟨aa,bb,cc,dz⟩
private theorem sizes {a b c d g u v:F[X]} {s:ℕ} (hs:297<s) (un:u≠0) (vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297):
 band (4*v.natDegree) s 4 (fourth a b c d g u v):=by
 unfold fourth
 rw[add_assoc,add_assoc,add_assoc]
 apply top (n:=3) hs
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine ⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=2) hs
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) hs
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];omega
 apply top (n:=0) hs
 ·by_cases z:d=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dd,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];omega
 by_cases z:g=0
 ·left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,dg,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];omega
private theorem clash {i m n d a b:ℕ} (hi:1 <= i) (ui:i<=8) (hm:m<=4) (hn:n<=4)
 (ha:a<=297) (hb:b<=297)
 (eq:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):i=8/\m=0:=by
 interval_cases i <;>omega
theorem avoid4 {a b c d g A B C₀ D G u v h:F[X]}
 (un:u≠0) (vn:v≠0) (cp:IsCoprime u v) (dh:h.natDegree=16384)
 (du:u.natDegree<=4224) (big:297<u.natDegree)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (dA:A.natDegree<=297) (dB:B.natDegree<=297) (dC:C₀.natDegree<=297)
 (dD:D.natDegree<=297) (dG:G.natDegree<=297)
 (live:g≠0)
 (eq:h*fourth a b c d g u v+fourth A B C₀ D G u v=0)
 (jump:∃i:ℕ,u.natDegree=v.natDegree+512*i/\0 < i)
 (exceptional:v.natDegree<=128 -> a=0 -> b=0 -> c=0 -> d=0 -> False):False:=by
 obtain ⟨i,di,pos⟩:=jump
 have hz:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have nn:fourth a b c d g u v≠0:=by
  intro z
  unfold fourth at z
  have dvd:u∣g:=(cp.pow_right (n:=4)).dvd_of_dvd_mul_right
    ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd dvd live).trans dg)
 have zz:fourth A B C₀ D G u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:297<512*i) un vn di da db dc dd dg).resolve_left nn
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:297<512*i) un vn di dA dB dC dD dG).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh,ta,tb] at rel
 obtain ⟨hi,hm0⟩:=clash pos (by omega) hm hn ha hb rel
 rw[hm0,zero_mul,add_zero] at ta
 have sm:(u*cube a b c d u v).natDegree<=4*v.natDegree+297:=by
  rw[show u*cube a b c d u v=fourth a b c d g u v-g*v^4 by unfold fourth cube;ring]
  have t:(g*v^4).natDegree<=4*v.natDegree+297:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  exact (natDegree_sub_le _ _).trans (max_le (by omega) t)
 have z:cube a b c d u v=0:=by
  by_contra nz
  rw[natDegree_mul un nz] at sm
  omega
 obtain ⟨za,zb,zc,zd⟩:=uABy un cp big db dc dd z
 exact exceptional (by omega) za zb zc zd
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem gap4 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=16383)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
theorem uCb5 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F}
 {p a b c d g A B C₀ D G:F[X]} (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (dA:A.natDegree<=297) (dB:B.natDegree<=297) (dC:C₀.natDegree<=297)
 (dD:D.natDegree<=297) (dG:G.natDegree<=297)
 (eq:linear η high5*fourth a b c d g S.U (S.e^S.ℓ)+fourth A B C₀ D G S.U (S.e^S.ℓ)=0)
 (mix:p*g=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C₀=0/\D=0/\G=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 change h*fourth a b c d g u v+fourth A B C₀ D G u v=0 at eq
 by_cases z:g=0
 ·have zG:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*cube a b c d u v+cube A B C₀ D u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold fourth at eq
   unfold cube
   rw[z,zG] at eq
   linear_combination eq
  have cap:(cube A B C₀ D u v).natDegree<=16383:=by
   have su:u.natDegree<=4224:=hi
   have sv:v.natDegree<=4224:=by omega
   unfold cube
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have hh:(B*u^2).natDegree<=B.natDegree+(u^2).natDegree:=natDegree_mul_le
    rw[natDegree_pow] at hh
    omega
   ·apply natDegree_mul_le.trans
    have hh:(C₀*u).natDegree<=C₀.natDegree+u.natDegree:=natDegree_mul_le
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap4 dh cap rel
  obtain ⟨aa,bb,cc,dd'⟩:=uABy f.un f.redU (by omega) db dc dd ab
  obtain ⟨xx,yy,zz,ww⟩:=uABy f.un f.redU (by omega) dB dC dD de
  exact ⟨aa,bb,cc,dd',z,xx,yy,zz,ww,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have tr:linear η high5*fourth a b c d g (linear η low5*S.e^128+p^128) (S.e^128)+
   fourth A B C₀ D G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq
  rwa[f.eu,f.len] at eq
 obtain ⟨⟨i,di,pos⟩,small⟩:=uDjZ η f.en cp top da db dc dd dg dA dB dC dD dG z tr mix
 apply avoid4 f.un vn f.redU dh hi (by omega) da db dc dd dg dA dB dC dD dG z eq
 ·exact ⟨i,by omega,pos⟩
 intro ev
 exact small (by omega) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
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
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem uD03 (f:Frame S 128 16384 hiK loK p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (cc:max S.e.natDegree p.natDegree<=33)
 {B:ℕ} (cheap:33+297<=B) (no:¬Witness S B)
 (w:Fin 5->Bool->K[X]) (dw:∀j i,(w j i).natDegree<=297)
 (eq:(∑j:Fin 5,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(4-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 5,(w j true+hiK*w j false)*v^j.val*S.U^(4-j.val))=0 at eq
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^4+
  (w 1 true+hiK*w 1 false)*v^1*S.U^3+(w 2 true+hiK*w 2 false)*v^2*S.U^2+
  (w 3 true+hiK*w 3 false)*v^3*S.U^1+(w 4 true+hiK*w 4 false)*v^4*S.U^0=0 at eq
 have div:S.U∣w 4 true+hiK*w 4 false:=by
  apply (f.redU.pow_right (n:=4)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^3+(w 1 true+hiK*w 1 false)*v*S.U^2+
   (w 2 true+hiK*w 2 false)*v^2*S.U+(w 3 true+hiK*w 3 false)*v^3),?_⟩
  change _*v^4=_
  linear_combination eq
 have mix:p*w 4 false=S.e*w 4 true:=by
  let a:=w 4 true
  let b:=w 4 false
  have da:=dw 4 true
  have db:=dw 4 false
  change a.natDegree<=297 at da
  change b.natDegree<=297 at db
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
 have rel:hiK*fourth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) S.U v+
   fourth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) S.U v=0:=by
  unfold fourth
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9⟩:=uCb5 ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false) (dw 4 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) (dw 4 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z5
 ·exact z1
 ·exact z6
 ·exact z2
 ·exact z7
 ·exact z3
 ·exact z8
 ·exact z4
 ·exact z9
theorem Frame.uCGT (f:Frame S 128 16384 hiK loK p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (k n c r B:ℕ) (ek:k<=297) (ene:n=4) (ec:c<=33)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:33+297<=B) (pos:0<r) (low:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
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
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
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
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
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
  have z:=uD03 f lo hi (cc.trans ec) cheap no w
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
end
end
