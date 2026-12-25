import ProximityPrize.SubmissionBinaryLower.AbRel60
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 585000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open Order60
namespace Batch
variable (b:Batch g p i)
theorem rowBound60 (a d:K[X]) (j:Fin 6):
 (pv a d j).natDegree≤2*max a.natDegree d.natDegree∧
 (qv a d j).natDegree≤2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree≤a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem special60 (R:Six) (good:b.su60 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree≤5000000∧(H=0→P0=0∧Q0=0):=by
 intro L P0 Q0 H
 obtain ⟨z,hz,β⟩:=Finset.exists_max_image b.W (fun z=>(b.β z).natDegree)
   (Finset.card_pos.mp (by have:=b.card;omega))
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain ⟨wd,wu⟩:=b.W60 hz
 have da:=b.bound5 _ (b.js60 R good (pv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (rowBound60 (p.B 0) (p.B 1) k).1)
 have db:=b.bound5 _ (b.js60 R good (qv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (rowBound60 (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree≤_ at da
 change Q0.natDegree≤_ at db
 change W≤_ at wd
 have kd:=mdeg60 b.k
 constructor
 ·have βd:=b.βdg hz
  apply (natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree≤b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.five_deg _ (b.js60 R good (pv (p.B 0) (p.B 1))) nz hz (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem any60 (R:Six) (good:b.su60 R true) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0) {v:Col} (nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*Order60.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain ⟨a,c⟩:=(b.special60 R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (inj4 (b.mat w b.u) nw (divB (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.fill60 R good (w j) (hw j)
  rw[update,eq_pt] at h
  exact div_pt (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end Square
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open Order60
namespace Batch
variable (b:Batch g p i)
section
theorem root60 {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) (ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(vroot i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.external60 hz x ht).2.2.2)
theorem vals60 {z:K} (hz:z∈b.W) (L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.Ready60 z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.root60 hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,Order60.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=vunit i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine ⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=vdvd i x (mul_ne_zero (b.βn hz) dn) dv
 rw[vmul i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem clean60 (hq:q=1∨q=2):
 ∃U⊆b.W,2000000000≤U.card∧∀w:Fin 4→K,(∀j,w j∈U)→(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4→K,(∀j,w j∈b.W)→(b.mat w b.u).det=0
 ·exact ⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain ⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2000000000≤U.card∧∀z∈U,b.Ready60 z by
  obtain ⟨U,sub,card,red⟩:=this
  exact ⟨U,sub,card,b.four_zero sub red⟩
 by_cases n:p.B 1=0
 ·have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[Parts.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (by omega)
  refine ⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.root60 (sub hz) x ht ff
  rw[e] at h;exact (a z hz x ht ff h).elim
 obtain ⟨R,su,v,dv⟩:=b.basis60 hq w hw nw
 have hn:=b.any60 R su w hw nw n dv
 obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (b.special60 R su).1
 refine ⟨U,sub,sz,fun z hz=>b.vals60 (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.fill60 R su z (sub hz)
 rw[update,eq_pt] at t
 exact t
theorem pencil (hq:q=1∨q=2):Nonempty (Pen b):=by
 have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z):e.natDegree≤40036:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact ((b.row z hz).ldiv _ _ da db).1
 obtain ⟨U,su,card,d0⟩:=b.clean60 hq
 obtain ⟨V,sub,sz,a,d,c,e,L,eq,k⟩:=mobius_ab47 hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.βdg (su h)) (fun z h=>gd z (su h)) d0
 let M:=fun j=>(L j).natDegree
 obtain ⟨t,_,big⟩:∃t∈Finset.range 40037,24999<(V.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=V) (t:=Finset.range 40037) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=(eq j hj).1;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=V.filter fun j=>M j=t
 have hs:H⊆V:=Finset.filter_subset ..
 refine ⟨⟨H,hs.trans (sub.trans su),big,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_⟩⟩
 ·intro z hz
  rw[b.au (su (sub (hs hz))),(eq z (hs hz)).2.1,(eq z (hs hz)).2.2]
  ring
 ·rcases k with ⟨kd,ke⟩|ne
  ·left;simp[kd,ke]
  ·right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
