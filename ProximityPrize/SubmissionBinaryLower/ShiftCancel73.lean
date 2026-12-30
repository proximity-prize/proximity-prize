import ProximityPrize.SubmissionBinaryLower.ShiftEdge73
import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Hi" => linear η AG6
local notation "Lo" => linear η AHr
local notation "E" => denom S 1
local notation "Sq" => (Hi^(2^1))
private theorem DQU:(Hi).natDegree=4096:=
 udv η AG6 12 (by decide) (by decide+kernel)
def Hcp (S:Source F) (t:ℕ):Prop:=
 ∀i:ℕ,512*(AFK i S.J S.e).natDegree<=1024*S.e.natDegree+t
private theorem Ftq (v:List BF64):(linear η v).coeff 0=0:=by
 by_contra ne
 obtain ⟨j,hj⟩:=usv η v 0 ne
 exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
private theorem Gb1 (f:Frame S 512 4096 Hi Lo p)
 {q:F[X]} (sp:ATk q) (zq:q.coeff 0=0)
 {t:ℕ} (eq:(S.U+E*q).natDegree=(E).natDegree+t):Hcp S t:=by
 let M:=Hi^(2^9)+Lo+q
 have sm:ATk M:=(((ueW η AG6).ASe 9).add (ueW η AHr)).add sp
 have mz:M.coeff 0=0:=by
  unfold M;rw[coeff_add,coeff_add,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,Ftq,Ftq,zq,zero_pow (by decide),add_zero,add_zero]
 have mp:∀n,M.coeff n≠0->∃r:ℕ,n=2^r:=by
  intro n ne
  exact sm n (Nat.pos_of_ne_zero (fun h=>ne (h.symm ▸ mz))) ne
 have de:(E).natDegree=512*S.e.natDegree:=by rw[DPM,one_mul,f.len]
 have id:S.J^(2^(7+2))=M*S.e^(2^(7+2))+(S.U+E*q):=by
  unfold M denom
  rw[f.ej,add_pow_char_pow _ _ 2,mul_pow,f.eu,f.len,pow_one]
  change Hi^(2^9)*S.e^512+p^512=(Hi^(2^9)+Lo+q)*S.e^512+(Lo*S.e^512+p^512+S.e^512*q)
  ring_nf
  simp only [CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero,zero_add]
 intro i
 have h:=Jn1 M S.J S.e _ 7 i mp id (by omega)
 omega
private theorem us (f:Frame S 512 4096 Hi Lo p):Pattern 512 E S.U Lo:=by
 simpa [oI] using f.jet_pattern (ueW η AHr) 0 1 (by decide)
private theorem sc {q:F[X]} (sq:ATk q) (b:F):ATk (C b*q):=by
 intro i hi hn
 rw[coeff_C_mul] at hn
 exact sq i hi (right_ne_zero_of_mul hn)
private theorem clip (f:Frame S 512 4096 Hi Lo p) {u q:F[X]} {v:ℕ}
 (hu:u.natDegree=(E).natDegree+v) (hq:q.natDegree=v) (hv:0<v):
 ∃ z:F,z≠0/\ (u+E*(C z*q)).natDegree<(E).natDegree+v:=by
 have qn:q≠0:=by intro h;rw[h,natDegree_zero] at hq;omega
 have un:u≠0:=by intro h;rw[h,natDegree_zero] at hu;omega
 have eqn:E*q≠0:=mul_ne_zero (EWf S 1 f.en) qn
 have dq:(E*q).natDegree=(E).natDegree+v:=by rw[natDegree_mul (EWf _ _ f.en) qn,hq]
 let z:= -u.leadingCoeff/(E*q).leadingCoeff
 refine ⟨z,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr un)) (leadingCoeff_ne_zero.mpr eqn),?_⟩
 rw[mul_left_comm]
 have le:(u+C z*(E*q)).natDegree<=(E).natDegree+v:=
  (natDegree_add_le _ _).trans (max_le hu.le ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:=le_antisymm le h
 have n:u+C z*(E*q)≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(u+C z*(E*q)).coeff (u+C z*(E*q)).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 rw[eq,coeff_add,coeff_C_mul,show (E*q).coeff ((E).natDegree+v)=(E*q).leadingCoeff by rw[<-dq];rfl,
   show u.coeff ((E).natDegree+v)=u.leadingCoeff by rw[<-hu];rfl,
   div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr eqn),add_neg_cancel]
private theorem prod {a c:ℕ} {u:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (b:ABj S a 0 c u):ABj S a (1*S.ℓ) c (E*u):=by
 simpa only [zero_add,add_zero] using (f.denom_pack 1).mul b
private theorem Ag5 {a c t:ℕ} {v:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (a0:ABj S a 0 c 1) (pv:ABj S a (1*S.ℓ) c v) (ht:0<t)
 (dv:v.natDegree=(E).natDegree+t):AXS S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have dn:(E).natDegree=512*S.e.natDegree:=by rw[DPM,f.len,one_mul]
 have pk:=prod η f a0
 rw[mul_one] at pk
 exact ⟨⟨E,EWf _ _ f.en,dn,pk⟩,⟨v,by intro hv;rw[hv,natDegree_zero] at dv;omega,by rw[dv,dn],pv⟩⟩
private theorem step (t:ℕ) (ht:0<t) {v g:F[X]} (pt:Pattern 512 E v g)
 (dv:v.natDegree=(E).natDegree+t):512∣t \/t<=256/\ ∃ j,t=2^j:=by
 by_cases h:512∣t
 .exact .inl h
 obtain ⟨j,rfl⟩:=pt.degree _ dv ht h
 have h8:j<=8:=by by_contra! b;exact h (pow_dvd_pow 2 (show 9<=j by omega))
 exact .inr ⟨Nat.pow_le_pow_right (by decide:0<2) h8,_,rfl⟩
private theorem K2 {a c t:ℕ} {v q:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (a0:ABj S a 0 c 1) (pv:ABj S a 0 c v) (ht:15<t)
 (diff:(v-q).natDegree<=15)
 (dv:(S.U+E*q).natDegree=(E).natDegree+t):AXS S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have uw:ABj S 0 (1*S.ℓ) 0 S.U:=by simpa [oI] using f.jet_pack (show 1<=1 by decide)
 have au:=a0.mul uw
 simp only [add_zero,zero_add,one_mul] at au
 have a':ABj S a (1*S.ℓ) c S.U:=by simpa using au
 refine Ag5 η f a0 (a'.add (prod η f pv)) (by omega) ?_
 have d:(E*(v-q)).natDegree<(S.U+E*q).natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  omega
 rw[show S.U+E*v=S.U+E*q+E*(v-q) by ring,natDegree_add_eq_left_of_natDegree_lt d,dv]
private theorem lower (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z:F}
 (pt:Pattern 512 E v (Lo+C z*Hi)):(E).natDegree+128<=v.natDegree:=by
 by_contra! KG
 have nt:=leadingCoeff_ne_zero.mpr (EWf S 1 f.en)
 have off (i:ℕ) (lo:128<=2^i) (hi:2^i<512):
   η (pI AHr i)+z*η (pI AG6 i)=0:=by
  have np:¬512∣2^i:=by have:=pow_pos (by decide:0<(2:ℕ)) i;omega
  have eq:=pt.EYE (2^i) np
  rw[coeff_eq_zero_of_natDegree_lt (by omega),coeff_add,coeff_C_mul,uek,uek] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nt
 have h1:=off 7 (by decide) (by decide)
 have h2:=off 8 (by decide) (by decide)
 have ne:pI AHr 7*pI AG6 8≠pI AHr 8*pI AG6 7:=by decide+kernel
 apply ne
 apply η.injective
 rw[map_mul,map_mul]
 linear_combination η (pI AG6 8)*h1-η (pI AG6 7)*h2
theorem single (f:Frame S 512 4096 Hi Lo p) {c:ℕ} {T:F[X]} (ht:T.natDegree<=15)
 (a0:ABj S 1 0 c 1) (a1:ABj S 1 0 c (Hi+T))
 (dy:S.U.natDegree=512*S.e.natDegree+4096):
 ∃t:ℕ,128<=t/\t<4096/\(512∣t \/t=128 \/t=256)/\
 AXS S 1 (1*S.ℓ) c (512*S.e.natDegree) t/\ Hcp S t:=by
 have de:(E).natDegree=512*S.e.natDegree:=by rw[DPM,one_mul,f.len]
 obtain ⟨z,_,hz⟩:=clip η f (u:=S.U) (by rw[de,dy]) (DQU η) (by decide)
 have sp:=sc (ueW η AG6) z
 have pt:=(us η f).add (f.pattern sp 1)
 have low:=lower η f pt
 let t:=(S.U+E*(C z*Hi)).natDegree-(E).natDegree
 have dt:(S.U+E*(C z*Hi)).natDegree=(E).natDegree+t:=by unfold t;omega
 refine ⟨t,by omega,by omega,?_,K2 η f a0 (a1.scale z) (by omega) ?_ dt,
  Gb1 η f sp (by rw[coeff_C_mul,Ftq,mul_zero]) dt⟩
 .rcases step t (by omega) pt dt with d|⟨u,j,hj⟩
  .exact .inl d
  by_cases hj7:j<=7
  .have l:2^j<=128:=Nat.pow_le_pow_right (by decide:0<2) hj7
   omega
  have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
  omega
 .rw[mul_add,add_sub_cancel_left]
  exact (natDegree_C_mul_le _ _).trans ht
private def BtP:List BF64:=[HE 3227057134488530523,HE 6552194486264937417,HE 3691073527086031813]
private theorem K3 (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z a:F} (nz:z≠0)
 (pt:Pattern 512 E v (Lo+(C z*Sq+C a*Hi))):(E).natDegree+64<=v.natDegree:=by
 have hh:AUS η 6 BtP Sq=1:=by
  rw[ujc,ui0,show dot 6 BtP (shift 1 AG6)=1 by decide+kernel,map_one]
 have hj:AUS η 6 BtP Hi=0:=by
  rw[ui0,show dot 6 BtP AG6=0 by decide+kernel,map_zero]
 have hu:AUS η 6 BtP Lo=0:=by
  rw[ui0,show dot 6 BtP AHr=0 by decide+kernel,map_zero]
 by_contra! sm
 have eq:AUS η 6 BtP (Lo+(C z*Sq+C a*Hi))=AUS η 6 BtP 0:=by
  apply B88
  intro i lo hi
  change i<6+3 at hi
  have m:(2:ℕ)^i<512:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi
  have np:¬512∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
  have ll:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
  have top:v.coeff ((E).natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have c0:=(pt.EYE _ np).symm.trans top
  rw[coeff_zero]
  exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr (EWf _ _ f.en))
 rw[BSA,BSA,BQg,BQg,hh,hj,hu,mul_zero,mul_one,zero_add,add_zero,B4v] at eq
 contradiction
theorem CC1 (f:Frame S 512 4096 Hi Lo p) {c:ℕ}
 (a0:ABj S 1 0 c 1) (a1:ABj S 1 0 c Hi)
 (dy:S.U.natDegree=512*S.e.natDegree+8192):
 ∃t:ℕ,64<=t/\t<8192/\t≠4096/\(512∣t \/t=64 \/t=128 \/t=256)/\
 AXS S 2 (1*S.ℓ) (2*c) (512*S.e.natDegree) t/\ Hcp S t:=by
 have de:(E).natDegree=512*S.e.natDegree:=by rw[DPM,one_mul,f.len]
 have ds:(Sq).natDegree=8192:=by rw[natDegree_pow,DQU];decide
 obtain ⟨z,nz,hz⟩:=clip η f (u:=S.U) (by rw[de,dy]) ds (by decide)
 have aux:∃a:F,(S.U+E*(C z*Sq+C a*Hi)).natDegree<(E).natDegree+8192/\
     (S.U+E*(C z*Sq+C a*Hi)).natDegree≠(E).natDegree+4096:=by
  by_cases eq:(S.U+E*(C z*Sq)).natDegree=(E).natDegree+4096
  .obtain ⟨a,_,ha⟩:=clip η f eq (DQU η) (by decide)
   refine ⟨a,?_⟩
   rw[mul_add,<-add_assoc]
   omega
  exact ⟨0,by simp only[map_zero,zero_mul,add_zero];exact ⟨hz,eq⟩⟩
 obtain ⟨a,hv,hn⟩:=aux
 let q:=C z*Sq+C a*Hi
 have sp:ATk q:=(sc ((ueW η AG6).ASe 1) z).add (sc (ueW η AG6) a)
 have pt:=(us η f).add (f.pattern sp 1)
 have low:=K3 η f nz pt
 have qz:q.coeff 0=0:=by
  unfold q
  rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,Ftq,
   zero_pow (by decide),mul_zero,mul_zero,add_zero]
 let t:=(S.U+E*q).natDegree-(E).natDegree
 have dt:(S.U+E*q).natDegree=(E).natDegree+t:=by unfold t;omega
 change (S.U+E*q).natDegree<(E).natDegree+8192 at hv
 change (S.U+E*q).natDegree≠(E).natDegree+4096 at hn
 change (E).natDegree+64<=(S.U+E*q).natDegree at low
 have l:ABj S 2 0 (2*c) 1:=by simpa only[one_pow,mul_one,mul_zero] using a0.pow 2
 have s:ABj S 2 0 (2*c) Sq:=by simpa only[mul_one,mul_zero,pow_one] using a1.pow 2
 have h:ABj S 2 0 (2*c) Hi:=by simpa only[mul_one,two_mul] using a1.mul a0
 have pq:ABj S 2 0 (2*c) q:=(s.scale z).add (h.scale a)
 refine ⟨t,by omega,by omega,by omega,?_,K2 η f l pq (by omega) (by simp) dt,Gb1 η f sp qz dt⟩
 rcases step t (by omega) pt dt with d|⟨u,j,hj⟩
 .exact .inl d
 by_cases hj6:j<=6
 .have l:2^j<=64:=Nat.pow_le_pow_right (by decide:0<2) hj6
  omega
 by_cases hj7:j=7
 .subst j;omega
 have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
 omega
