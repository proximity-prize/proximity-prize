import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section ProofsTLongCaps68
section UnitTSourceMin67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucw
local notation "emb" => (algebraMap BF64 K)
theorem u26 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 ->
 (ucY D x=1 \/ udQ D x=1) ->
 ord x (ext (A.terminalY B))=0:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw[atSite.site_values.2.1,atSite.site_values.2.2]
 intro g0 h
 have hk:kind.isNode=1:=by
  clear * - h
  cases kind <;> norm_num [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at *
 have hh:=pr.originY1 hk
 change (data.pointNumbers x m).secondNumerator=0 at g0
 rw[g0,if_neg (by decide)] at hh
 exact hh
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67
section UnitTLongCaps68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucw
local notation "emb" => (algebraMap BF64 K)
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end ProofsTLongCaps68
section ProofsTSharp68
section UnitTPolar67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uAkI {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) (g:n.secondNumerator=0) :
 n.secondNumerator-n.firstDirection<=0 \/ 1<=kind.lowAllowance \/ 2<=n.leading:=by
 by_cases hi:1<=kind.lowAllowance
 ·exact .inr (.inl hi)
 have h0:kind.lowAllowance=0:=by clear * - hi; cases kind <;>norm_num [TerminalSiteKind.lowAllowance] at *
 have wi: n.secondNumerator-n.firstDirection<=
    2*n.terminalDenominator+n.finalSource+kind.lowAllowance:=(ul6 p g).2.2.2.1
 have pos:=p.uiX
 have gf:=p.first_numerator_nonneg
 have cf:=p.cross_polynomial_nonneg
 have r:=p.second_factor
 have dt:=p.D_eq
 have p₀:=p.polar_triangle
 have p₁:=p.polar_eq
 have p₂:=p.phi_eq
 have p₃:=p.w_eq
 have m:=p.effective_pole_nonneg
 have d:=p.determinant_lower
 unfold TerminalPointNumbers.halfPole at d
 have k:=p.det_eq
 clear p
 omega
theorem uBBw (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 ->
 ord x (ext (planeMap (A.secondG B)))-ord x (ext R)<=0 \/
  1<=ucY D x \/ 2<=ord x (ext (planeMap (D.gj 2))) :=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.1]
 exact uAkI pr
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTPolar67
section UnitTSharp68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem red68 (A:NativeAlphaData s p q R T) :
  IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(inv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
local notation "jK" => (algebraMap K L)
private theorem uCCD (A:NativeAlphaData s p q R T) (x:L) :
  ord x (ext (planeMap Ndom))=0 ->
  0<ord x (ext (planeMap A.G)) ->
  ord x (ext (planeMap A.Y))=0:=by
 let a:=A.G.map jK
 let b:=A.layer.den.map jK
 let source:=A.Y.map jK
 let γ:=(jK) A.gamma
 let M:=Ndom.map jK
 intro ho pos
 simp only[ucj] at ho pos ⊢
 change 0<(a.rootMultiplicity x:ℤ) at pos
 change (M.rootMultiplicity x:ℤ)=0 at ho
 change (source.rootMultiplicity x:ℤ)=0
 have an:a≠0:=by intro h; simp [h] at pos
 have Mn:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have cp:IsCoprime a b:=(red68 A).map (Polynomial.mapRingHom jK)
 have no_common (e:a.eval x=0):b.eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp
  have bad:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,en,mul_zero,add_zero] at bad
  exact zero_ne_one bad
 have eq:M.eval x*(b.eval x)^4=γ^4*source.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=> (p.map jK).eval x) A.layer.locator
  simpa only [M,a,b,source,γ,NativeAlphaData.G,NativeAlphaData.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 have me:M.eval x≠0:=by
  intro Mr
  have u:=(rootMultiplicity_pos Mn).mpr Mr
  omega
 have ge:a.eval x=0:=(rootMultiplicity_pos an).mp (by exact_mod_cast pos)
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro se
 rw[ge,se,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
 exact mul_ne_zero me (pow_ne_zero 4 (no_common ge)) eq
private theorem uCXN (s:ubh D) (x:L) (y:K)
  (bn:D.gj 1≠0) (vn:ext (planeValue s+planeMap (C y))≠0)
  (vo:ord x (ext (planeValue s+planeMap (C y)))= -1) :
  1<=ord x (ext (planeMap (D.gj 1))) :=by
 have b:ext (planeMap (D.gj 1))≠0:=extend_ne (plane_ne bn)
 have b0:0<=ord x (ext (planeMap (D.gj 1))):=by rw[ucj];positivity
 apply uAVu x b vn b0 (by decide : (0:ℤ)<1) (by decide) vo
 right
 rw[<-map_mul,uh8,mul_add,<-map_mul,ufR,
  us8,ufU,<-map_add,ucj]
 positivity
private theorem uDbF {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) (ho:kind.isNode=0)
 (outside:0<n.firstNumerator -> n.initialSource=0)
 (kg:1<n.determinantRoot) (r:2*n.terminalDenominator+n.finalSource=1)
 (g:n.secondNumerator=0) (w:n.secondNumerator-n.firstDirection=1) :
 n.leading=2 /\ n.middle=0 /\ n.wronskianOrder=1:=by
 have hi:kind.lowAllowance=0:=by
  clear * - ho
  cases kind<;>norm_num[TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode] at *
 have al:=uAkI p g
 have b:=p.middle_lower
 have c:=p.uiX
 have d:=p.D_eq
 have f:=p.first_factor
 have y:=p.first_source_simple
 have o:=p.second_factor
 have e:=p.second_source_simple
 have z:=p.cross_polynomial_nonneg
 have g0:=p.first_numerator_nonneg
 have u:=p.polar_eq
 have v:=p.w_eq
 have t:=p.phi_eq
 have x:=p.polar_triangle
 have x':=p.shift_triangle
 have q:=p.wronskian
 have m:=p.effective_pole_nonneg
 have mn:=p.effective_pole_cap
 have pe:=p.polar_exact
 unfold TerminalPointNumbers.halfPole at pe
 have low:=p.quartic_limit
 have lead:=p.quartic_first
 clear p
 obtain ⟨ha,hG⟩:n.leading=2/\n.firstNumerator=0:=by
  clear low lead pe m mn
  omega
 have hm:0<n.effectivePole:=by omega
 have he:=lead hm
 omega
theorem uAB1 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 let w:=g-ord x (ext R)
 let u:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
 g=0 -> u=1 -> w=1 -> ord x (ext A.terminalK)<=1:=by
 intro g w u hg hu hw
 by_contra! hk
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,t⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 let n:=data.pointNumbers x m
 change n.secondNumerator=0 at hg
 change 2*n.terminalDenominator+n.finalSource=1 at hu
 change n.secondNumerator-n.firstDirection=1 at hw
 change 1<n.determinantRoot at hk
 have ho:kind.isNode=0:=by
  have he:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases he with h|h
  ·exact h
  have hz:=t.originY1 h
  change n.finalSource=(if 0<n.secondNumerator then 1 else 0) at hz
  rw[if_neg (by clear * - hg;omega)] at hz
  clear * - hu hz
  omega
 have om:=site.site_values.1.trans ho
 obtain ⟨a,b,q1⟩:=uDbF t ho (uCCD A x om) hk hu hg hw
 change ord x (ext (planeMap (D.gj 2)))=2 at a
 change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))=0 at b
 change ord x (ext (planeMap q))=1 at q1
 have rr:ord x (ext R)= -1:=by
  change n.secondNumerator-ord x (ext R)=1 at hw
  clear * - hw hg
  omega
 have ye:ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))=1:=by
  have e:=t.second_source_simple
  change n.finalSource=0\/n.finalSource=1 at e
  change n.finalSource=1
  clear * - hu e
  omega
 obtain ⟨y,d,M,st,me,_,_,_,_,_,mp,mq,_,_,_,pos,_,_,_,_,polar,_,_,wl,_,_⟩:=
  uAil A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
   data.R_ne input.Tn data input.norm input.width input.cap input.primitive x
 have iz:ucY D x=0:=by clear * - st me om;omega
 let a₀:=ext (planeMap (D.gj 2))
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let N:=ext (planeMap Ndom)
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+N*T₀^4
 have an:a₀≠0:=extend_ne (plane_ne D.ucc)
 have mn:N≠0:=extend_ne (plane_ne (fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega))
 have me':ord x N=kind.isNode:=site.site_values.1
 obtain ⟨Hn,hSlope⟩:=data.uAB7 x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x N+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
 have hSlope':ord x H=n.leading+3*kind.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [me'] at hSlope
 have Wform:H=(a₀*N^3)*W:=by
  have eq:H/a₀=N^3*R₀^4+N^4*T₀^4:=by
   simpa only [H,a₀,N,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext input.norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=> Hn (by rw[Wform,h,mul_zero])
 have W_eq:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have wh:=congrArg (ord x) Wform
  rw[ord_mul x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,ord_mul x an (pow_ne_zero 3 mn),
   ord_pow x mn,me'] at wh
  change ord x H=n.leading+3*kind.isNode+ord x W at wh
  linarith only[hSlope',wh]
 have v3:ord x W= -3:=by
  have ye':n.finalSource=1:=ye
  rw[W_eq,ye']
  clear * - hw
  omega
 change -(max (ord x a₀ + 3*ucY D x)
   (max (4*M+4*ucY D x-d)
    (2*M+ord x a₀+2*ucY D x-(ord x (ext (planeMap (D.gj 1)))-d))))<=ord x W at wl
 change ord x a₀=2 at a
 rw[v3,iz,a] at wl
 have hh:M=1:=by
  change (M+1)/2>ord x (ext (planeMap q))-M ->
    ord x (ext (planeMap q))-M-ucY D x-ord x a₀=2*ord x (ext R) at polar
  clear * - wl b me om iz q1 mq mp polar a rr
  omega
 obtain ⟨vn,vo⟩:=pos (by rw[hh];decide)
 have bp:=uCXN s x y input.bn vn (by rw[vo,iz,hh,<-me,om];decide)
 clear * - bp om b
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSharp68
end ProofsTSharp68
end
section
section UnitJMass52
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
namespace ukN
variable {F:Type} [Field F]
section
def base52:List BF64:=[elt 0xc82075be007ffdae,elt 0x415ef51567df0905,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1]
def top52:List BF64:=[elt 0x4a41ee7999c7f0bb,elt 0x778affbe3d66a96f,elt 0xc5eba22f5f53ce05,elt 0xaa11931116bbc1cf,elt 0x8d4f38e66dc75d6c,elt 0xf942708d93b9639f,elt 0xf60399a4dd9e6971,elt 1]
theorem split (η:BF64 →+* F) [CharP F 2]:
  linear η high5=linear η base52+(linear η top52)^128:=by
 have h:high5=plus base52 (shift 7 top52):=by decide +kernel
 rw[show (128:ℕ)=2^7 by decide,ujc,h]
 unfold linear
 rw[lplus]
def BitForm (f:F[X]):Prop:= Sparse f/\f.natDegree<=128
private theorem bits {f:F[X]} (sf:BitForm f) {n:ℕ} (hn:f.coeff n≠0):
  n<=8\/n=16\/n=32\/n=64\/n=128:=by
 by_cases h:n<=8
 ·exact .inl h
 have hi: n<=128:=(le_natDegree_of_ne_zero hn).trans sf.2
 obtain ⟨i,rfl⟩:=sf.1 n (by omega) hn
 have a:4<= i:=by
  by_contra! t
  have w:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i<=3 by omega)
  omega
 have b:i<=7:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 interval_cases i<;>decide
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem pair {p q:F[X]} (hp:BitForm p) (hq:BitForm q)
  (i j:ℕ) (ij:i=16/\j=32\/i=16/\j=64\/i=32/\j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have sub:s⊆Finset.antidiagonal (i+j):=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only;omega
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[s,show i≠j by omega]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=i+j:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have:=bits hp (left_ne_zero_of_mul ne:p.coeff u≠0)
 have:=bits hq (right_ne_zero_of_mul ne:q.coeff v≠0)
 omega
private theorem triple {p q r:F[X]} (hp:BitForm p) (hq:BitForm q) (hr:BitForm r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have sub:s⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·have a:(p*q).coeff 48=_:=pair hp hq 16 32 (by decide)
  have b:(p*q).coeff 80=_:=pair hp hq 16 64 (by decide)
  have c:(p*q).coeff 96=_:=pair hp hq 32 64 (by decide)
  simp[s,a,b,c]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 obtain ⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul ne:(p*q).coeff u≠0)
 have bi:=bits hp hi
 have bj:=bits hq hj
 have bv:=bits hr (right_ne_zero_of_mul ne:r.coeff v≠0)
 omega
theorem topBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η top52):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
theorem baseBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η base52):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
theorem lowBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η low5):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
private def minor (a b c:List BF64):BF64:=
 (atIndex a 4*atIndex b 5+atIndex a 5*atIndex b 4)*atIndex c 6+
 ((atIndex a 4*atIndex b 6+atIndex a 6*atIndex b 4)*atIndex c 5+
  (atIndex a 5*atIndex b 6+atIndex a 6*atIndex b 5)*atIndex c 4)
theorem nonzero [CharP F 2] (η:BF64 →+* F):
  (linear η top52*linear η base52*linear η low5).coeff 112≠0:=by
 rw[triple (topBits η) (baseBits η) (lowBits η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only[uek,<-map_mul,<-map_add]
 exact (map_ne_zero η).mpr (show minor top52 base52 low5≠0 by unfold minor; simp only [<- FastBF64.fastMul_eq]; decide +kernel)
variable [CharP F 2]
private theorem tiny {a b:F[X]} (ha:a.natDegree<=4) {j:ℕ}
  (nz:(a*b^128).coeff j≠0):∃ k:ℕ,128*k<=j/\j<=128*k+4:=by
 obtain ⟨u,v,e,hu,hv⟩:=factor nz
 obtain ⟨k,hk,_⟩:=uiL b 7 v hv
 have h: u<=4:=(le_natDegree_of_ne_zero hu).trans ha
 refine ⟨k,?_⟩
 norm_num at hk
 omega
private theorem zeroPair {a p q:F[X]} (ha:a.natDegree<=4) (hp:BitForm p) (hq:BitForm q)
  (b:F[X]) (n:ℕ) (cn:n<=4):
  (a*b^128*(p*q)).coeff (129*n+112)=0:=by
 by_contra nz
 obtain ⟨j,k,e,hj,hk⟩:=factor nz
 obtain ⟨i,lo,hi⟩:=tiny ha hj
 obtain ⟨x,y,hxy,hx,hy⟩:=factor hk
 have bx:=bits hp hx
 have by':=bits hq hy
 have bj:i<=n:=by omega
 have bq:x+y<=256:=by omega
 have li:i=n\/i+1=n:=by omega
 rcases li with rfl|rfl<;>omega
private theorem liveTriple {a p q r:F[X]} (ha:a.natDegree<=4) (an:a≠0)
  (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have dn:(a*a^128).natDegree=129*a.natDegree:=by
  rw[natDegree_mul an (pow_ne_zero _ an),natDegree_pow]
  omega
 rw[coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 ·exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw[<-dn];exact leadingCoeff_ne_zero.mpr (mul_ne_zero an (pow_ne_zero _ an))) nz
 ·rintro ⟨j,k⟩ mem outside
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain ⟨i,lo,hi⟩:=tiny ha (left_ne_zero_of_mul h:(a*a^128).coeff j≠0)
  obtain ⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h:(p*q*r).coeff k≠0)
  obtain ⟨x,y,hxy,hx,hy⟩:=factor hu
  have bx:=bits hp hx
  have by':=bits hq hy
  have bv:=bits hr hv
  have bj:i<=a.natDegree:=by omega
  have bq:x+y+v<=384:=by omega
  have li:i=a.natDegree\/i+1=a.natDegree\/i+2=a.natDegree:=by omega
  apply outside
  rw[Prod.mk.injEq]
  rcases li with hi|hi|hi<;>omega
 ·intro h
  exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
theorem incompatible {a b c d p q r:F[X]}
  (ha:a.natDegree<=4) (hb:b.natDegree<=4) (hc:c.natDegree<=4) (hd:d.natDegree<=4)
  (an:a≠0) (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0)
  (eq:((a*p+c)*q+(b*p+d))*(a^128*r+b^128)=(a*p+c)*(c^128*r+d^128)):False:=by
 have one:BitForm (1:F[X]):=by
  refine ⟨?_,by simp⟩
  intro n pos hn
  exact False.elim (hn (coeff_eq_zero_of_natDegree_lt (by simpa using pos)))
 have e:a*a^128*(p*q*r)+a*b^128*(p*q)+c*a^128*(q*r)+c*b^128*(q*1)+
   b*a^128*(p*r)+b*b^128*(p*1)+d*a^128*(r*1)+d*b^128*(1*1)=
   a*c^128*(p*r)+a*d^128*(p*1)+c*c^128*(r*1)+c*d^128*(1*1):=by
  linear_combination eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*a.natDegree+112)) e
 simp only[coeff_add,zeroPair ha hp hq b _ ha,zeroPair hc hq hr a _ ha,
  zeroPair hc hq one b _ ha,zeroPair hb hp hr a _ ha,zeroPair hb hp one b _ ha,
  zeroPair hd hr one a _ ha,zeroPair hd one one b _ ha,zeroPair ha hp hr c _ ha,
  zeroPair ha hp one d _ ha,zeroPair hc hr one c _ ha,zeroPair hc one one d _ ha,add_zero] at z
 exact liveTriple ha an hp hq hr nz z
theorem uCOB {b c d p q r:F[X]}
  (hb:b.natDegree<=4) (hc:c.natDegree<=4) (hd:d.natDegree<=4)
  (bn:b≠0) (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0)
  (dq:q.natDegree<=64) (dr:r.natDegree<=64)
  (eq:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have q2:BitForm (q^2):=⟨hq.1.twist 1,by rw[natDegree_pow];omega⟩
 have r2:BitForm (r^2):=⟨hr.1.twist 1,by rw[natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only[coeff_add,zeroPair hc q2 hr b _ hb,zeroPair hd hq hr b _ hb,
  zeroPair hc hq r2 c _ hb,zeroPair hc hq hr d _ hb,add_zero] at z
 exact liveTriple hb bn hp hq hr nz z
end
section
open uoI
variable [CharP F 2]
private theorem filterMul (i:ℕ) (p q:F[X]):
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
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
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
private theorem stratum {A B W p h a b w:F[X]} {i:ℕ}
  (_dA:A.natDegree<=600) (dB:B.natDegree<=600) (dW:W.natDegree<=2048) (dh:h.natDegree=128)
  (e:A*h^128+B=W*p^128)
  (ea:residue 128 i A=Polynomial.X^i*a^128) (eb:residue 128 i B=Polynomial.X^i*b^128)
  (ew:residue 128 i W=Polynomial.X^i*w^128)
  (db:128*b.natDegree<=B.natDegree) (dw:128*w.natDegree<=W.natDegree):
  a*h+b=w*p/\w^128*A=W*a^128/\w^128*B=W*b^128:=by
 have sm:=congrArg (residue 128 i) e
 rw[residue_add,filterMul,filterMul,ea,eb,ew,mul_assoc,mul_assoc,<-mul_add] at sm
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) sm
 have r:a*h+b=w*p:=by
  have pe:(a*h+b)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   exact s
  have z:(a*h+b-w*p)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7,pe,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have id:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
  linear_combination w^128*e-W*s
 have t:w^128*A=W*a^128:=by
  by_contra hn
  have hn':h≠0:=by intro zz;rw[zz,natDegree_zero] at dh;omega
  have top:16384<=((w^128*A-W*a^128)*h^128).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr hn) (pow_ne_zero _ hn'),natDegree_pow,dh]
   omega
  rw[id] at top
  have small: (W*b^128-w^128*B).natDegree<=2648:=by
   apply (natDegree_sub_le _ _).trans
   apply max_le
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  omega
 rw[t,sub_self,zero_mul] at id
 exact ⟨r,t,(sub_eq_zero.mp id.symm).symm⟩
private theorem obstruction [PerfectRing F 2]
  {A B C₀ D W p e y h l:F[X]}
  (dA:A.natDegree<=600) (dB:B.natDegree<=600) (dC:C₀.natDegree<=600) (dD:D.natDegree<=600)
  (dW:W.natDegree<=2048) (dh:h.natDegree=128) (an:A≠0\/B≠0) (wn:W≠0)
  (e₁:A*h^128+C₀=W*e^128) (e₂:B*h^128+D=W*p^128)
  (mix:(e*y+p)*(A*l+B)=e*(C₀*l+D))
  (sh:BitForm h) (sy:BitForm y) (sl:BitForm l) (nz:(h*y*l).coeff 112≠0)
  (dy:y.natDegree<=64) (dl:l.natDegree<=64):False:=by
 let T:=if A=0 then B else A
 have tn:T≠0:=by unfold T;split<;>tauto
 let i:=T.natDegree%128
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨w,ew,dw⟩:=root i W
 have nz₁:a≠0\/b≠0:=by
  by_contra! z
  have top:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr tn
  have eq: (residue 128 i T).coeff T.natDegree=T.coeff T.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  have tr:residue 128 i T=0:=by
   unfold T
   split
   ·rw[eb,z.2,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
   rw[ea,z.1,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  rw[tr,coeff_zero] at eq
  exact top eq.symm
 obtain ⟨x₁,x₂,x₃⟩:=stratum dA dC dW dh e₁ ea ec ew dc dw
 obtain ⟨y₁,y₂,y₃⟩:=stratum dB dD dW dh e₂ eb ed ew dd dw
 have rel:((a*h+c)*y+(b*h+d))*(a^128*l+b^128)=(a*h+c)*(c^128*l+d^128):=by
  rw[x₁,y₁]
  apply mul_left_cancel₀ wn
  linear_combination w*w^128*mix-w*(e*y+p)*l*x₂-w*(e*y+p)*y₂+w*e*l*x₃+w*e*y₃
 by_cases az:a=0
 ·simp only[az,zero_pow (by decide:(128:ℕ)≠0),zero_mul,zero_add] at rel
  exact uCOB (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
   (nz₁.resolve_left (not_not.mpr az)) sh sy sl nz dy dl rel
 exact incompatible (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
  (by omega) az sh sy sl nz rel
theorem projected [PerfectRing F 2] (η:BF64 →+* F)
  {A B C₀ D W p e U:F[X]}
  (dA:A.natDegree<=435) (dB:B.natDegree<=435) (dC:C₀.natDegree<=435) (dD:D.natDegree<=435)
  (lo:15808<=U.natDegree) (wn:W≠0)
  (e₁:A*linear η high5+C₀=W*e^128) (e₂:B*linear η high5+D=W*U)
  (eu:U=linear η low5*e^128+p^128) (mix:p*B=e*D):False:=by
 have dW:W.natDegree<=2048:=by
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have dl:(B*linear η high5+D).natDegree<=435+16384:=by
   apply (natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add dB (ujC η high5 14
    (by decide)))) (by omega)
  rw[e₂,natDegree_mul wn un] at dl
  omega
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dh:h.natDegree=128:=udv η top52 7 (by decide) (by decide +kernel)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 have dB':(B-A*l).natDegree<=499:=(natDegree_sub_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dl)))
 have dC':(C₀+A*y).natDegree<=499:=(natDegree_add_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dy)))
 have dD':(D-C₀*l+(B-A*l)*y).natDegree<=600:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_
  ·exact natDegree_mul_le.trans ((Nat.add_le_add dC dl).trans (by decide))
  exact natDegree_mul_le.trans ((Nat.add_le_add dB' dy).trans (by decide))
 have an:A≠0\/B-A*l≠0:=by
  by_contra! z
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have bz:B=0:=by simpa [z.1] using z.2
  rw[bz,zero_mul,zero_add] at e₂
  rw[e₂,natDegree_mul wn un] at dD
  omega
 rw[split η] at e₁ e₂
 change A*(y+h^128)+C₀=W*e^128 at e₁
 change B*(y+h^128)+D=W*U at e₂
 change U=l*e^128+p^128 at eu
 rw[eu] at e₂
 apply obstruction (A:=A) (B:=B-A*l) (C₀:=C₀+A*y) (D:=D-C₀*l+(B-A*l)*y)
  (e:=e) (p:=p) (by omega) (by omega) (by omega) dD' dW dh an wn
  _ _ _ (topBits η) (baseBits η) (lowBits η) (nonzero η) dy dl
 ·linear_combination e₁
 ·linear_combination e₂-l*e₁
 linear_combination mix
end
section
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear
private theorem packed (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree<=145) (dp:p.natDegree<=145):
  Packed S 1 0 145 Hi/\Packed S 1 0 145 1:=by
 constructor
 ·refine ⟨here S.e*C Hi-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((here_deg _).trans dp)
   rw[natDegree_C,add_zero]
   exact (here_deg _).trans de
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  rw[map_sub,map_mul,see_here,see_here,see_eval,pow_zero,one_mul,pow_one]
  change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
  rw[f.high R σ x y]
  linear_combination hJ
 refine ⟨here S.e,(here_deg _).trans de,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,mul_one,pow_one,pow_zero,one_mul,see_here]
private theorem mix [CharP F 2] (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3)) {B D W:F[X]} (dB:B.natDegree<=435) (dD:D.natDegree<=435)
  (e₂:B*Hi+D=W*S.U):p*B=S.e*D:=by
 by_contra n
 apply no
 refine ⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
 ·apply (natDegree_sub_le _ _).trans_lt
  apply max_lt
  ·exact natDegree_mul_le.trans_lt ((Nat.add_le_add dp dB).trans_lt (by omega))
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add de dD).trans_lt (by omega))
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw[f.ej];linear_combination -S.e*e₂
 rw[nil,add_zero,z,map_sub,map_mul,map_mul]
 have hv:(eval₂RingHom σ x) S.J=0:=hJ
 have hu:(eval₂RingHom σ x) S.U=0:=hU
 rw[hv,hu,zero_mul,mul_zero,sub_zero]
variable [CharP F 2] [PerfectRing F 2]
private theorem narrow (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3)) {A B C₀ D:F[X]}
  (dA:A.natDegree<=435) (dB:B.natDegree<=435) (dC:C₀.natDegree<=435) (dD:D.natDegree<=435)
  (eq:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0/\B=0/\C₀=0/\D=0:=by
 have ex:S.e^S.ℓ∣A*Hi+C₀:= f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw[mul_comm (S.e^S.ℓ)] at hw
 have hx:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw[<-eq,hw]
  ring
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 have nh:Hi≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 ·have low (a c:F[X]) (dc:c.natDegree<=435) (he:a*Hi+c=0):a=0/\c=0:=by
   by_cases az:a=0
   ·exact ⟨az,by simpa [az] using he⟩
   have dl:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul az nh,dh];omega
   have d':=(natDegree_add_eq_left_of_natDegree_lt dl)
   rw[he,natDegree_zero,natDegree_mul az nh,dh] at d'
   omega
  rw[wn,zero_mul] at hw hx
  obtain ⟨a,c⟩:=low A C₀ dC hw
  obtain ⟨b,d⟩:=low B D dD hx
  exact ⟨a,b,c,d⟩
 rw[f.len] at hw
 exact False.elim (projected η dA dB dC dD lo wn hw hx
  (by rw[f.eu,f.len]) (mix η f hi dp no dB dD hx))
private theorem independent (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3))
  (w:Bool × Bool × Fin (435+1) -> F) (hn:w≠0):
  (∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)≠0:=by
 let r (i j:Bool):=row (fun t => w (i,j,t))
 let g (i:Bool) := ∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have eq:(∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)=∑ i,pick Hi 1 i*g i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold square
  ring
 rw[eq]
 intro z
 simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
 have rd (i j:Bool):(r i j).natDegree<=435:=row_deg _
 obtain ⟨a,b,c,d⟩:=narrow η f lo hi dp no (rd true true)
  (show (-(r true false)).natDegree<=435 by rw[natDegree_neg];exact rd _ _)
  (rd false true)
  (show (-(r false false)).natDegree<=435 by rw[natDegree_neg];exact rd _ _)
  (by linear_combination z)
 have zr:∀ i j,r i j=0:=by
  rintro (_|_) (_|_)
  ·exact neg_eq_zero.mp d
  ·exact c
  ·exact neg_eq_zero.mp b
  exact a
 apply hn
 funext ⟨i,j,t⟩
 exact row_zero _ (zr i j) t
theorem u8E (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.U.natDegree<=18560):Cut S ((16819+S.U.natDegree)/3):=by
 have t:=f.top
 have de:S.e.natDegree<=145:=by omega
 have dp:p.natDegree<=145:=by omega
 obtain ⟨ph,po⟩:=packed η f de dp
 have dh:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 by_contra no
 obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl
 let P:=square Hi 1 S.U (S.e^S.ℓ) 435
 have pk (z):Packed S 1 S.ℓ (145+435) (P z):=by
  have a:Packed S 1 0 145 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show 145+0+z.2.2.val<=145+435 by omega)
 have top (z):(P z).natDegree<=16384+S.U.natDegree+435:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add
   ·unfold pick
    split
    ·exact dh.le
    simp
   unfold pick
   split
   ·exact le_rfl
   rw[natDegree_pow,f.len]
   omega
  rw[natDegree_X_pow];omega
 have count:(145+435+1)*3<Fintype.card (Bool × Bool × Fin (435+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S P 1 S.ℓ (145+435) 3 _ pk top
  (independent η f (by omega) de dp no) (by rw[f.len];decide) count
 exact no ⟨3,by decide,q,hq,by omega,cut⟩
end
end ukN
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec8:List BF64:=[elt 0x770f4fdaf13f1456,elt 0xc516015e772d64b6,elt 0x549360d363e517d,elt 0xd03f0b31c6217456]
private theorem hi8:readVec η 6 vec8 (linear η high8)=1:=by
 rw[ui0,show dot 6 vec8 high8=1 by decide +kernel,map_one]
private theorem lo8_0:readVec η 6 vec8 ((linear η low8)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 vec8 (shift 0 low8)=0 by decide +kernel,map_zero]
private theorem lo8_1:readVec η 6 vec8 ((linear η low8)^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 vec8 (shift 1 low8)=0 by decide +kernel,map_zero]
private def vec9:List BF64:=[elt 0xb2fb509f52a72d4c,elt 0x85f32030579ceb87]
private theorem hi9:readVec η 6 vec9 (linear η high9)=1:=by
 rw[ui0,show dot 6 vec9 high9=1 by decide +kernel,map_one]
private theorem lo9_0:readVec η 6 vec9 ((linear η low9)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 vec9 (shift 0 low9)=0 by decide +kernel,map_zero]
private theorem uBUY (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<= c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<= V/\V<=512/\Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(linear η high8).natDegree<=2048:=ujC η high8 11 (by decide)
 have st2:=f.start (ueW η high8) hd (hi8 η) 2
 have st1:=f.reduce (ueW η low8) dt 1 (by decide)
  (lo8_1 η) 1024 st2 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η low8) dt 0 (by decide)
  (lo8_0 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem uBUZ (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<= c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+2048):
  ∃ V:ℕ,64<= V/\V<=1024/\Axis S 1 (1*1024) c (d+1*(1024*d)) V:=by
 have hd:(linear η high8).natDegree<=2048:=ujC η high8 11 (by decide)
 have st1:=f.start (ueW η high8) hd (hi8 η) 1
 have st0:=f.reduce (ueW η low8) dt 0 (by decide)
  (lo8_0 η) 1024 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem uBUa (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<= c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=2048*S.e.natDegree+1024):
  ∃ V:ℕ,64<= V/\V<=512/\Axis S 1 (1*2048) c (d+1*(2048*d)) V:=by
 have hd:(linear η high9).natDegree<=1024:=ujC η high9 10 (by decide)
 have st1:=f.start (ueW η high9) hd (hi9 η) 1
 have st0:=f.reduce (ueW η low9) dt 0 (by decide)
  (lo9_0 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem uC8s (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=1536):Cut S 460:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uAum η f rfl cc (by omega) dt
 apply grid u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uC8t (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=2048):Cut S 640:=by
 have t:=f.top
 by_cases ed:S.e.natDegree=0
 ·obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uBUY η f rfl cc (by omega) dt
 by_cases small:V<=319
 ·apply grid u v w 5 1 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1\/k.val=2:=by omega
   have hk':k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u v w 11 1 1 319 43 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
omit [CharP F 2] in
private theorem uC8u (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=2560):Cut S 810:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 5 3 0 511 23 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uC8v (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=3072):Cut S 1250:=by
 have t:=f.top
 by_cases z:S.e.natDegree=0
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 6 0 1023 20 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases one:S.e.natDegree=1
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=uBUZ η f rfl cc (by omega) dt
  apply grid u (flat S) w 2 0 1 63 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1:=by omega
   have hk':k'.val=0\/k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=5:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 8 1 0 1023 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uC8w (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (dy:S.U.natDegree=3072):Cut S 635:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uBUa η f rfl cc (by omega) dt
 by_cases small:V<=319
 ·apply grid u (flat S) w 12 0 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1\/k.val=2:=by omega
   have hk':k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u (flat S) w 15 0 1 319 29 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
end
structure Caps52 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level32_52:H=32->15808<=y->16768<=y\/16000+4*z<=y\/m<=11800
 level128_52:H=128->(y<=4352->2*m<=680+y)/\(4608<=y->5376<=y\/2*m<=520+y)
 level64_52:H=64->(y<=8576->3*m<=8448+y->6*m+z<=3*y+11880)/\(548864+16*z<=67*y->9216<=y\/3*m<=8900+y)
 level256_52:H=256->(y=1536->m<=460)/\(y=2048->m<=640)/\(y=2560->m<=810)/\
  (3072<=y->3584<=y\/m<=1250)
 level512_52:H=512->3072<=y->4096<=y\/m<=635
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uAHN (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps52 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps52 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_,?_,?_⟩
 ·intro hh lo
  have hp:j=5:=uAHN _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:16768<=(U.natDegree:ℤ)
  ·exact .inl hi
  right
  by_cases gap:16000+4*(B.den.natDegree:ℤ)<=U.natDegree
  ·exact .inl gap
  have uAp5:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
  exact .inr (by omega)
 ·intro hh
  have hp:j=7:=uAHN _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  constructor
  ·intro low
   have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+680)/2) (.inl (by omega))))
   omega
  intro lo
  by_cases high:5376<=(U.natDegree:ℤ)
  ·exact .inl high
  right
  have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+520)/2) (.inr (by omega))))
  omega
 ·intro hh
  have hp:j=6:=uAHN _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  constructor
  ·intro lo old
   by_cases top:S.U.natDegree<=6528
   ·have x:=bound _ (f.witness (uC83 emb f top))
    omega
   have yb:6656<=S.U.natDegree:=by omega
   omega
  intro lo
  by_cases high:9216<=(U.natDegree:ℤ)
  ·exact .inl high
  right
  have x:=bound _ (f.witness (uC82 emb f (by omega) (by omega)))
  omega
 ·intro hh
  have hp:j=8:=uAHN _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  refine ⟨?_,?_,?_,?_⟩
  ·intro h
   exact bound _ (f.witness (uC8s emb f (by omega)))
  ·intro h
   exact bound _ (f.witness (uC8t emb f (by omega)))
  ·intro h
   exact bound _ (f.witness (uC8u emb f (by omega)))
  intro lower
  by_cases upper:3584<=(U.natDegree:ℤ)
  ·exact .inl upper
  exact .inr (bound _ (f.witness (uC8v emb f (by omega))))
 ·intro hh lower
  have hp:j=9:=uAHN _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases upper:4096<=(U.natDegree:ℤ)
  ·exact .inl upper
  exact .inr (bound _ (f.witness (uC8w emb f (by omega))))
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJMass52
section UnitJPaint65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
theorem bits {p:F[X]} (hp:Sparse p) {n:ℕ} (hn:p.coeff n≠0) (hi:n<128):
  n<=2\/n=4\/n=8\/n=16\/n=32\/n=64:=by
 by_cases low:n<=2
 ·exact .inl low
 obtain ⟨i,rfl⟩:=hp n (by omega) hn
 have k:i<=6:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 7<= i by omega)
  omega
 interval_cases i<;>omega
theorem power (p:F[X]) (r j:ℕ) :
  (p^(2^j)).coeff (r*2^j)=(p.coeff r)^(2^j):=by
 have eq:p=∑n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv => lhs; rw[eq,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 intro h
 have z:p.coeff r=0:=by by_contra a;exact h (mem_support_iff.mpr a)
 rw[z,map_zero,zero_pow (by positivity),coeff_zero]
private theorem pick20 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 20=
 (a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,4),(4,16)}
 have sub:t⊆Finset.antidiagonal 20:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=20:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick36 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 36=
 (a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,4),(4,32)}
 have sub:t⊆Finset.antidiagonal 36:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=36:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick68 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 68=
 (a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,4),(4,64)}
 have sub:t⊆Finset.antidiagonal 68:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=68:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick24 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 24=
 (a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,8),(8,16)}
 have sub:t⊆Finset.antidiagonal 24:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=24:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick40 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 40=
 (a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,8),(8,32)}
 have sub:t⊆Finset.antidiagonal 40:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=40:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick72 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 72=
 (a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,8),(8,64)}
 have sub:t⊆Finset.antidiagonal 72:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=72:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick48 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 48=
 (a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,16),(16,32)}
 have sub:t⊆Finset.antidiagonal 48:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=48:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick80 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 80=
 (a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,16),(16,64)}
 have sub:t⊆Finset.antidiagonal 80:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=80:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick96 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 96=
 (a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,32),(32,64)}
 have sub:t⊆Finset.antidiagonal 96:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=96:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
theorem uAG9 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 112=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 16+(a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,16),(80,32),(48,64)}
 have sub:t⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick80 ha hb,pick48 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem uAG8 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 104=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,8),(72,32),(40,64)}
 have sub:t⊆Finset.antidiagonal 104:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick72 ha hb,pick40 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=104:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick88 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 88=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,8),(72,16),(24,64)}
 have sub:t⊆Finset.antidiagonal 88:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t,pick80 ha hb,pick72 ha hb,pick24 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=88:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem uAG7 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 100=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,4),(68,32),(36,64)}
 have sub:t⊆Finset.antidiagonal 100:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick68 ha hb,pick36 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=100:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick84 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 84=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,4),(68,16),(20,64)}
 have sub:t⊆Finset.antidiagonal 84:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 ·simp[add_assoc,t,pick80 ha hb,pick68 ha hb,pick20 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=84:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJPaint65
end
