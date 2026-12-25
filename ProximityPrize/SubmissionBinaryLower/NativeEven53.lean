import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false





set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem mid47 (f:Frame S 256 8192 a b p)
  (lo:4096< S.U.natDegree) (hi:S.U.natDegree<4480):
  Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤33:=by omega
 by_cases small:S.e.natDegree=16
 ·by_cases eq:S.U.natDegree=4224
  ·have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  ·have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
 ·let T:=S.U.natDegree-256*S.e.natDegree
  have low:512≤ T:=by unfold T;omega
  have high:T≤4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
end NewGrid
structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16→31000≤y∨192*m≤2097152+67*y
 level64_47:H=64→(y≤8320∧5*m≤8192+3*y)∨65536+z≤8*y
 level32_51:H=32→y≤15744→384*m≤2097152+16*z+131*y
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq47 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps47 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_⟩
 ·intro hh
  have h4:j=4:=pow_eq47 _ 4 hh
  subst j
  exact joint16_64 A B J e jn en gd ed num sites
 ·intro hh
  have h6:j=6:=pow_eq47 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree≤8*U.natDegree
  ·exact .inr (by omega)
  have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
  change ((U.natDegree:ℤ)≤8320∧3*Mass (A.secondG B) U sites≤8448+(U.natDegree:ℤ))∨65536+(B.den.natDegree:ℤ)≤8*(U.natDegree:ℤ) at old
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree≤4096
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  ·have:=bound _ (f.witness (mid47 f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=pow_eq47 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤8192
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
  let c:=S.e.natDegree+S.U.natDegree/128
  let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
  have q:=f.smallSquare c (3*c) M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by unfold M;omega) (by omega)
  have:=bound _ (f.witness q)
  unfold M c at this
  omega
end
section
structure Caps53 (H z y m:ℤ):Prop extends Caps48 H z y m where
 rect32_1:H=32→y≤15744→384*m≤2097152+131*y
 rect32_2:H=32→y≤15104→640*m≤4194304+138*y
 rect32_3:H=32→y≤14016→896*m≤6291456+149*y
 rect32_4:H=32→y≤12736→1152*m≤8388608+164*y
 rect64_3:H=64→y≤7552→1792*m≤6291456+277*y
 rect64_2:H=64→y≤7808→1280*m≤4194304+266*y
 rect64_1:H=64→y≤8064→768*m≤2097152+259*y
 rect128_3:H=128→y≤3840→3584*m≤6291456+533*y
 level32_53:H=32→y≤15744→384*m≤2097152+16*z+131*y
 level64_53:H=64→y<8192→4*m≤3*y+1072
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq53 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps53 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps48 A B j J e jn en gd ed num sites
 refine ⟨cap,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,(caps47 A B j J e jn en gd ed num sites).level32_51,?_⟩
 ·intro hh hy
  have hp:j=5:=pow_eq53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  let c:=S.U.natDegree/128
  let M:=(16384+S.U.natDegree+3*c)/3
  have cut:=f.rectCut53 hd 1 c (3*c) 3 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=5:=pow_eq53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  let c:=S.U.natDegree/128
  let M:=(32768+S.U.natDegree+10*c)/5
  have cut:=f.rectCut53 hd 2 c (10*c) 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=5:=pow_eq53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  let c:=S.U.natDegree/128
  let M:=(49152+S.U.natDegree+21*c)/7
  have cut:=f.rectCut53 hd 3 c (21*c) 7 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=5:=pow_eq53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  let c:=S.U.natDegree/128
  let M:=(65536+S.U.natDegree+36*c)/9
  have cut:=f.rectCut53 hd 4 c (36*c) 9 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=6:=pow_eq53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  let c:=S.U.natDegree/256
  let M:=(24576+S.U.natDegree+21*c)/7
  have cut:=f.rectCut53 hd 3 c (21*c) 7 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=6:=pow_eq53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  let c:=S.U.natDegree/256
  let M:=(16384+S.U.natDegree+10*c)/5
  have cut:=f.rectCut53 hd 2 c (10*c) 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=6:=pow_eq53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  let c:=S.U.natDegree/256
  let M:=(8192+S.U.natDegree+3*c)/3
  have cut:=f.rectCut53 hd 1 c (3*c) 3 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 ·intro hh hy
  have hp:j=7:=pow_eq53 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high7).natDegree=4096:=linear_degree emb high7 12 (by decide) (by decide +kernel)
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  let c:=S.U.natDegree/512
  let M:=(12288+S.U.natDegree+21*c)/7
  have cut:=f.rectCut53 hd 3 c (21*c) 7 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
  have v:=bound _ (f.witness cut)
  unfold M c at v
  omega
 intro hh hy
 by_cases hi:6144<(U.natDegree:ℤ)
 ·have old:=cap.level64_46 hh
  dsimp only[U] at old hi hy ⊢
  omega
 have hp:j=6:=pow_eq53 _ 6 hh
 subst j
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have x:=bound _ (f.witness (price64_53 emb f (by omega)))
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
def Ticket49 (P:ℤ) (db dt:ℚ) (x:ℕ → ℚ) (z m:ℚ):Prop :=
 ∀ (A0 A1 V D0 U F W AA C0 JT:ℤ),0≤ A0 → 0≤ C0 → 0≤ AA → U≤ W →
  (∀ {i b v k t y w a G c:ℤ},
    AstraLog6430.EvenReal48 P i b v k t y w a G c →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+JT*(if 0< G then y else 0)) →
  EvenRow49 A0 A1 V D0 U F W AA C0 JT x z m db dt
def EvenRow50 (A0 A1 V D0 U F W AA C0 JT Q:ℤ) (x:ℕ → ℚ) (z m db dt back:ℚ):Prop :=
 2*(V*x 6-A0*(x 4+x 5)+A1*x 5)+2*(2*D0+U+W)*db+(2*D0+3*U-W)*dt ≤
  2*(D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+JT*m+Q*back)
def Ticket50 (P:ℤ) (db dt:ℚ) (x:ℕ → ℚ) (z m back:ℚ):Prop :=
 ∀ (A0 A1 V D0 U F W AA C0 JT Q lev52:ℤ),0≤ A0 → 0≤ C0 → 0≤ AA → U≤ W → 0≤ Q → 0≤lev52 →
  (∀ {i b v k t y w a G c u τ:ℤ},
    AstraLog6430.EvenReal48 P i b v k t y w a G c → 0≤ u → 8*k-4*w-34-31*i≤ u →
     0≤τ → MidBill52 i k t w a y G (u+8*τ) →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+JT*(if 0< G then y else 0)+Q*(u+lev52*τ)) →
  EvenRow50 A0 A1 V D0 U F W AA C0 JT Q x z m db dt (back+lev52*dt)
theorem Ticket50.old {P:ℤ} {db dt:ℚ} {x:ℕ→ℚ} {z m back:ℚ} (h:Ticket50 P db dt x z m back) :
  Ticket49 P db dt x z m:=by
 intro A0 A1 V D0 U F W AA C0 JT hA hC hAA hW pay
 simpa only [EvenRow50,EvenRow49,Int.cast_zero,zero_mul,add_zero] using
  h A0 A1 V D0 U F W AA C0 JT 0 0 hA hC hAA hW le_rfl le_rfl (fun st _ _ _ _=>by simpa only [zero_mul,add_zero] using pay st)
theorem even_global49 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole)
  (j:ℕ) (level:16≤((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:EvenPowers47 data j)
  : ∃ m:ℤ,
    B6444Jet.Caps53 ((2^j:ℕ):ℤ) B.den.natDegree (alphaY (C A.eta) B.num B.den).natDegree m ∧
    m≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ∧
    Ticket50 ((2^j:ℕ):ℤ) cut.natDegree pole.natDegree (terminalCoordinates A B r)
     ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) m (rebate49 D cut pole):=by
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let sites:Finset L:=((
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ terminalSupport dt
 let joint:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 refine ⟨joint,B6444Jet.caps53 A B j J e Jn en gPow dPow num43 sites,?_,?_⟩
 ·have sy:terminalSupport y ⊆ sites:=by intro x hx; simp[sites,hx]
  have hy:spatialDegree y=((alphaY (C A.eta) B.num B.den).natDegree:ℤ) :=
   (wall1_global_degrees data input.bn input.qn input.q2 input.width).2.2.1
  rw[←hy,←terminal_sum_degree y sites sy]
  unfold joint B6444Jet.Mass
  apply Finset.sum_le_sum
  intro x _
  split
  ·exact le_rfl
  change 0≤ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  rw[extended_polynomial_order]
  exact Int.natCast_nonneg _
 intro A0 A1 V D0 U F W AA C0 JT Q lev52 hA hC hAA hW hQ hZ pay
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx; simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; simp[sites,hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites) :
   2*(V*alphaThreeCredit D x-A0*squarePolarAllowance D x+A1*orderOneCredit D x) +
    2*(2*D0+U+W)*ord x db+(2*D0+3*U-W)*ord x dt ≤
    2*(D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
    AA*(ord x (ext lead)-odd x)+C0*terminalDerivativeCharge j J x+JT*(if 0< ord x g then ord x y else 0)+Q*((refund49 D cut pole x:ℤ)+lev52*ord x dt)):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order j J Jn x
  have hz:=terminal_power_order j e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero → orderOneCredit D x=0:=by intro h;subst kind;exact zero_site47 atSite
  have hh:16≤ H:=by exact level
  have ss:=arithmetic_site data input atSite pr
  have rr:=evenReal48 (n:=n) (b:=orderOneCredit D x) (P:=H) (c:=terminalDerivativeCharge j J x)
   pr ss (Or.inr hh) hGdiv hc km
  have mv:=moved x m kind atSite pr
  have rh:=data.paypoint50 input.p2 input.q2 input.r2 cut pole x atSite pr
  have zz:=sweep49 (n:=n) (kind:=kind) (P:=H) (c:=terminalDerivativeCharge j J x)
   (bc:=orderOneCredit D x) (db:=ord x db) (dt:=ord x dt) (A0:=A0) (A1:=A1)
   (V:=V) (D0:=D0) (U:=U) (F:=F) (W:=W) (AA:=AA) (C0:=C0) (JT:=JT)
   pr mv bcz rr hh hc hC hAA hW hQ (Int.natCast_nonneg _) rh
   (data.midTicket52 input.p2 input.q2 input.r2 cut pole x atSite pr input.bn) hZ pay
  exact zz
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
  terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
  sum_one_credit D sites sb,osum,asum,terminal_sum_degree db sites sdb,
  terminal_sum_degree dt sites sdt,dgdb,dgdt] at sum
 change _≤2*(_+JT*joint+Q*((∑x∈sites,(refund49 D cut pole x:ℤ))+lev52*(pole.natDegree:ℤ))) at sum
 have bd:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by exact_mod_cast refund49_sum D cut pole sites
 have low:=mul_le_mul_of_nonneg_left (sum_allowance_le D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw[hg,hy,hr] at sum
 have row :
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))+
    4*(2*D0+U+W)*(cut.natDegree:ℤ)+2*(2*D0+3*U-W)*(pole.natDegree:ℤ) ≤
   2*D0*spatialDegree (nativeDeterminantValue p q r)+
   4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
   4*F*(alphaY (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)+4*JT*joint+4*Q*((rebate49 D cut pole:ℤ)+lev52*pole.natDegree):=by
  linarith only[sum,mul_le_mul_of_nonneg_left bd hQ,low,charge,congrArg (D0*·) hk,congrArg (U*·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at qRow
 unfold EvenRow50 qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow]
end
section
private theorem nodal66 (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 → n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=B6407ExteriorNative.locator_degree
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[extended_polynomial_order] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def EvenProof53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ∃P:ℤ,Point39.Levels53 P∧32≤P ∧
  Point39.Witness53 .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem evenNative53 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤j) (large:32≤((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:EvenPowers47 data j)
  : EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree:=by
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites:Finset L:=((
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds)
 let joint:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne tn)]; exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx; simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; simp[sites,hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by exact_mod_cast refund49_sum D cut pole sites
 have low:=sum_allowance_le D sites
 have charge:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=sourceParts53 A B input.bn input.width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have levels:=(Point39.choose53 j H rfl large).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':Point39.Line53) (lev:Point39.Level53 P H)
   (eligible:Point39.Eligible53 .even P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (terminalDerivativeCharge j J x) (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x)
    (refund49 D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order j J Jn x
  have hz:=terminal_power_order j e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero → orderOneCredit D x=0:=by intro h;subst kind;exact zero_site47 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
  have one:=one_le_allowance (D:=D) x
  rw[ai] at one
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.direct53 input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.ticket53 input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain ⟨dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (nodal66 data x m atSite pr)
  simp only[Point39.Line53.atSite,Point39.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=Point39.aggregate53 (m:=.even) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[Point39.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[Point39.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
    sum_one_credit D sites sb,osum,asum,terminal_sum_degree db sites sdb,terminal_sum_degree dt sites sdt,
    terminal_sum_degree ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 refine ⟨min H 2048,levels,le_min large (by decide),?_⟩
 unfold U at claim
 push_cast at claim
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim ⊢
 push_cast
 exact claim
