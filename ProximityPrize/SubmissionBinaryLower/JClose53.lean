import ProximityPrize.SubmissionBinaryLower.JMixed53
import ProximityPrize.SubmissionBinaryLower.JLinear53
import ProximityPrize.SubmissionBinaryLower.JSquare52
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Uniform53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
theorem relax {u v:ℕ} (h:Cut S u) (le:u≤v):Cut S v:=by
 obtain ⟨r,pos,g,gn,d,w⟩:=h
 exact ⟨r,pos,g,gn,d.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)),w⟩
private theorem separate64 (y:ℕ) (lo:3328≤y) (dy:256∣y) (a:y≠4096) (b:y≠8192) :
  Function.Injective (fun z : Fin (1+1) × Fin (16+1) × Fin (0+1) × Fin (255+1) =>
   z.1.val*8192 + z.2.1.val*y + z.2.2.1.val*0 + z.2.2.2.val):=by
 have aux (i j i' j' x x':ℕ) (li:i≤1) (lxx:x≤255) (lx:x'≤255)
   (h:i*8192+j*y+x=i'*8192+j'*y+x') (li':i'≤1):j≤j':=by
  by_contra! ne
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le
  rw [hv,add_mul] at h
  have sm:v≤2:=by
   by_contra! bad
   have bound:3*3328≤v*y:=Nat.mul_le_mul bad lo
   omega
  have big:1≤v:=by omega
  interval_cases v <;> omega
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only [Nat.mul_zero,add_zero] at eq
 have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega
private theorem special6a (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 2650:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree≤16:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step6 η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 31 2 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
    simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 13 _ (by decide) (by rw [f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
   simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
 ·omega
 ·decide
private theorem special6b (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=8192):Cut S 5200:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+8192:=by omega
 have cc:0+max 0 p.natDegree≤32:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=8192) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step6big η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 2 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
    simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 12 _ (by decide) (by rw [f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
   simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
 ·omega
 ·decide
theorem price6a (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 by_cases ep:0<S.e.natDegree
 ·exact Pole53.at6_9344 η f ep hi
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 by_cases a:S.U.natDegree=4096
 ·exact relax (special6a η f e a) (by omega)
 by_cases b:S.U.natDegree=8192
 ·exact relax (special6b η f e b) (by omega)
 have cc:0+max 0 p.natDegree≤37:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len];decide)
 ·exact separate64 _ (by omega) (by omega) a b
 ·omega
 ·decide
theorem price6b (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:9472≤S.U.natDegree) (hi:S.U.natDegree≤10880):
  Cut S ((8319+S.U.natDegree)/3):=by
 by_cases ep:0<S.e.natDegree
 ·simpa using Pole53.at6_10880 η f ep hi
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have cc:0+max 0 p.natDegree≤42:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len];decide)
 ·exact separate64 _ (by omega) (by omega) (by omega) (by omega)
 ·omega
 ·decide
private theorem special7 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 2108:=by
 have t:=f.top
 have dt:S.U.natDegree=512*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree≤8:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step7_4096 η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 3 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
    simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
  ·omega
  ·decide
 apply grid v w (flat S) 15 1 0 255 31 _ (by decide) (by rw [f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
   simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
 ·omega
 ·decide
theorem price7a (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (hi:S.U.natDegree≤768):Cut S 278:=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have t:=f.top
 exact relax (Affine53.rank72 η f (by omega) (by omega)) (by decide)
theorem price7b (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:1024≤S.U.natDegree) (hi:S.U.natDegree≤3840):
  Cut S ((S.U.natDegree-160)/2):=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 by_cases dp:p.natDegree≤2
 ·exact relax (Affine53.rank72 η f e dp) (by omega)
 by_cases d:p.natDegree=4
 ·by_cases miss:p.coeff 3=0
  ·exact relax (Affine53.rank74 η f e d.le miss) (by omega)
  exact relax (Mixed53.cut74 η f e d miss) (by omega)
 by_cases d3:p.natDegree=3
 ·obtain ⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
  apply grid u v (flat S) 6 7 0 255 52 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d5:p.natDegree=5
 ·obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 2 6 0 255 20 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d6:p.natDegree=6
 ·obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 2 5 0 255 17 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d7:p.natDegree=7
 ·obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 255 14 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 omega
theorem price7c (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:4096≤S.U.natDegree) (hi:S.U.natDegree≤6144):
  Cut S ((S.U.natDegree+120-128*S.e.natDegree)/2):=by
 have t:=f.top
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 by_cases a:S.U.natDegree=4096
 ·exact relax (special7 η f e a) (by omega)
 by_cases d9:p.natDegree=9
 ·obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d10:p.natDegree=10
 ·obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d11:p.natDegree=11
 ·obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 2 1 0 127 5 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 by_cases d12:p.natDegree=12
 ·obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw [f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext <;> dsimp only <;> omega
  ·omega
  ·decide
 omega
end Uniform53
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem jointDirect53 (G U:K[X]) (sites:Finset L):Mass G U sites≤(U.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x ∈ sites, (((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw [extended_polynomial_order,extended_polynomial_order]
  split <;> omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 direct:m≤y
 p32:H=32→(64≤y∧y≤12736∧1152*m≤8388608+164*y)∨(12800≤y∧y≤14016∧896*m≤6291456+149*y)∨
  (14080≤y∧y≤15104∧640*m≤4194304+138*y)∨(15168≤y∧y≤15744∧384*m≤2097152+131*y)∨
  (15808≤y∧y≤18560∧3*m≤16819+y)∨18624≤y
 p64:H=64→(128≤y∧y≤3072)∨(3200≤y∧y≤9344∧256*m≤8319+164*y)∨
  (9472≤y∧y≤10880∧3*m≤8319+y)∨11008≤y
 p128:H=128→(256≤y∧y≤768∧m≤278)∨(1024≤y∧y≤3840∧2*m+160≤y)∨
  (4096≤y∧y≤6144∧2*m+z≤y+120)∨6400≤y
 p256:H=256→(y=512∧m≤1)∨(y=1024∧m≤64)∨(y=1536∧m≤172)∨
  (2048≤y∧y≤2560∧m≤266)∨(3072≤y∧y≤3584∧m≤834)∨(4096≤y∧y≤4608∧m≤1240)∨5120≤y
 p512:H=512→(y=1024∧m≤1)∨(y=2048∧m≤128)∨(y=3072∧m≤205)∨
  (y=4096∧2*m+z≤2048)∨5120≤y
 p1024:H=1024→(y=2048∧z=0∧m≤1)∨4096≤y
 pow:1024<H→2048≤H
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_joint53 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x
theorem joint53 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨jointDirect53 _ _ _,?_,?_,?_,?_,?_,cap.level1024,cap.pow⟩
 ·intro hh
  have hp:j=5:=pow_joint53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree≤12736
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.rectCut53 hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree≤14016
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.rectCut53 hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree≤15104
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.rectCut53 hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree≤15744
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.rectCut53 hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree≤18560
  ·left
   have v:=bound _ (f.witness (Narrow52.price32 emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=pow_joint53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree≤3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree≤9344
  ·left
   have v:=bound _ (f.witness (Uniform53.price6a emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree≤10880
  ·left
   have v:=bound _ (f.witness (Uniform53.price6b emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=pow_joint53 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree≤768
  ·left
   have v:=bound _ (f.witness (Uniform53.price7a emb f (by omega)))
   omega
  right
  by_cases l3840:S.U.natDegree≤3840
  ·left
   have v:=bound _ (f.witness (Uniform53.price7b emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree≤6144
  ·left
   have v:=bound _ (f.witness (Uniform53.price7c emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=pow_joint53 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree≤512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (inject8 _))
   omega
  right
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.witness (Affine53.rank81sharp emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree≤1536
  ·left
   have v:=bound _ (f.witness (Pole53.at8_2560 emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree≤2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_2560 emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (Affine53.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree≤3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_5120 emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (Mixed53.cut83 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree≤4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_5120 emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   ·have v:=bound _ (f.witness (Affine53.rank84 emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (Mixed53.cut84 emb f (by omega) (by omega) miss))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=pow_joint53 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (inject9 _))
   omega
  right
  by_cases l2048:S.U.natDegree≤2048
  ·left
   have v:=bound _ (f.witness (Affine53.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree≤3072
  ·left
   have v:=bound _ (f.witness (Pole53.at9_4096 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree≤4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at9_4096 emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil
    rw [nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
