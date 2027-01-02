import ProximityPrize.SubmissionBinaryLower.AbOctLocal81
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
open oct81
namespace Batch
variable (b:Batch g p i){z:K}
def su81(R:Eight)(d:Bool):Prop:=∀j,j≠7\/d=false->∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem octDet8(nf:¬(f.restrict b.sub).aAR)(R:Eight)(fit:b.su81 R false):R.det=0:=by
 by_contra dn
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>fit j (.inr rfl))
 let L₀:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 4
 let M:=L₀.updateCol 1 fun j=>L₀ j 1+b.k.m • L₀ j 5
 let L₂:=M.updateCol 2 fun j=>M j 2+b.k.m • M j 6
 let L:=L₂.updateCol 3 fun j=>L₂ j 3+b.k.m • L₂ j 7
 have eq:L.det=R.det:=by
  have d0:L₀.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 8)≠4) _
  have d1:M.det=L₀.det:=Matrix.det_updateCol_add_smul_self L₀ (by decide:(1:Fin 8)≠5) b.k.m
  have d2:L₂.det=M.det:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 8)≠6) b.k.m
  exact(Matrix.det_updateCol_add_smul_self L₂ (by decide:(3:Fin 8)≠7) b.k.m).trans (d2.trans (d1.trans d0))
 have hl (j:Fin 8):L j=pt (b.A (w j)) (b.β (w j)) (C ((w j)^q)):=by
  funext k
  fin_cases k<;>simp[L,L₂,M,L₀,hr j,b.au (hw j),pt,-map_pow]<;>ring
 have d0:L.det≠0:=eq.symm ▸ dn
 let u:F->Fin 8→ℤ:=fun x j=>if v4 i x b.T=0 then
    min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))) else
    (v4 i x (b.row (w j) (hw j)).E-3*v4 i x (loc (DF.ueZ (b.row (w j) (hw j)).D)))/4
 have paid (x:F)(nt:v4 i x b.T=0):(∑j,u x j)<=v4 i x L.det:=by
  have col:∀j k,GF i x (L j k) ((if k.val<4 then (0:ℤ) else 0)+u x j):=by
   intro j k
   rw[hl]
   apply(VP x _ (a4 i x (b.A (w j))) (a4 i x (b.β (w j))) k).weaken
   simp only[u,nt,if_true,ite_self,zero_add]
   split<;>omega
  have h0:=coX L x 0 0 (u x) col d0
  simpa using h0
 let roots:Fin 8->Finset F:=fun j=>
  let y:=b.row (w j) (hw j)
  let T:=loc (DF.ueZ y.D)
  ((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset)∪(T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 8→ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,u x j
 obtain⟨idx,_,EV⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 let y:=b.row z hz
 let T:=loc (DF.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have inside (x:F)(ht:0<v4 i x b.T):
    (∀a,∃w,∃hw:w∈b.W,L a=pt (b.A w) (b.β w) (C (w^q)) /\
     u x a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ y.D)))/4) /\
    u x idx=(v4 i x y.E-3*v4 i x (loc (DF.ueZ y.D)))/4:=by
  refine⟨?_,if_neg (ne_of_gt ht)⟩
  intro a
  refine⟨w a,hw a,hl a,?_⟩
  have abl:DF.ueZ (b.row (w a) (hw a)).D=DF.ueZ y.D:=by
   unfold DF.ueZ
   rw[show (b.row (w a) (hw a)).D.k=y.D.k from b.orders (w a) (hw a) z hz]
  unfold u
  rw[if_neg (ne_of_gt ht),abl]
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.octPoint8 hz idx (hl idx) d0 x (u x)
   (inside x)
   (fun nt=>⟨paid x nt,le_of_eq (if_pos nt).symm⟩))
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=am7 i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=am7 i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=am7 i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[DF.urk] at tr
 have vg:=ajY i R.det G
 have vb:=ajY i b.B G
 have vl:=ajY i r.l G
 have ve:=ajY i y.E G
 have vw:=ajY i (p.BB z) G
 have localbd:=b.cps hz
 let U:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*U+r.l.natDegree<=b.κ+y.E.natDegree+3:=by
  unfold U y
  omega
 have up:4*U+2097163+8*y.D.n3<=8*b.κ:=by
  have joint:=(b.bM1 z hz).joint
  unfold y at *
  omega
 have offsum:=ajY i (loc (off y.σ)) G
 have offset:2*(y.Δ.natDegree:ℤ)+aoO y.σ+4*y.D.n3+5+2*(loc (off y.σ)).natDegree<=2*(b.κ:ℤ):=by
  have sy:=y.w.cap.syz
  rw[<-y.dd2,natDegree_pow,<-y.lh] at sy
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  clear*-sy st
  omega
 obtain⟨g1,g2,g3⟩:=b.iVO nf hz
 have extra:1000*(b.κ:ℤ)+275*(r.l.natDegree:ℤ)<=319678000+1200*(b.row z hz).D.n3:=by
  have st:=b.sameκ z hz
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
  have wr:=b.uty z hz
  have top:=(b.bM1 z hz).aKA.1
  have no:=y.nop63
  have lo:=y.D.hWF_lo
  change 5242875<=y.D.W_F+1 at lo
  change cost y.D+r.l.natDegree=b.κ at st
  unfold ub2.cost at st
  norm_num[wY] at st
  unfold y at no ll lo st
  clear*-st ll wr top no lo
  omega
 have pay:=(b.bM1 z hz).oct881 (b.u6S hz).1 (by positivity) (b.u6S hz).2 offset (b.fvW hz) extra (b.loV hz).2 (by omega) _ g1 g2 g3 U (by unfold y at bu;omega) (by unfold y at up;omega)
 let a:Fin 8→ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 8→ℕ:=fun k=>if k.val<4 then U-(b.β z).natDegree else 0
 have dg:=bG6 R a c (by
  intro j k
  rw[hr j]
  have ub:(b.u (w j)).natDegree<=a j+(U-(b.β z).natDegree):=by
   have e:=b.cVn hz (hw j)
   unfold a U y
   omega
  apply(ptd _ _ _ _ _ ub (le_refl _) (natDegree_C _) k).trans
  unfold c a
  split<;>omega)
 have cost:(∑k,c k)=4*(U-(b.β z).natDegree):=by
  simp only[Fin.sum_univ_succ]
  norm_num[c]
  omega
 rw[cost] at dg
 have gc:(∑j,gap j)<=8*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) EV
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,u x j:=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=8*(((b.β z).natDegree:ℤ)-∑x∈G,u x idx) at gc
 have le:(b.β z).natDegree<=U:=by unfold U y;omega
 unfold y at *
 omega
theorem octDet7(nf:¬(f.restrict b.sub).aAR)(R S₀:Eight)(fit:b.su81 R true)
 (abl:∀j,j≠7->S₀ j=R j)
 (size:∀k,(S₀ 7 k).natDegree<=3*max (p.B 0).natDegree (p.B 1).natDegree)
 (hi:524288+R.det.natDegree<=S₀.det.natDegree):R.det=0:=by
 by_contra dn
 obtain⟨z₀,hz₀,_⟩:=fit 0 (.inl (by decide))
 choose w hw hr using (show ∀j,∃z∈b.W,j≠7->R j=pt (b.u z) (b.β z) (C (z^q)) from by
  intro j
  by_cases hj:j=7
  ·exact ⟨z₀,hz₀,fun h=>(h hj).elim⟩
  obtain⟨z,hz,he⟩:=fit j (.inl hj)
  exact⟨z,hz,fun _=>he⟩)
 let L₀:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 4
 let M:=L₀.updateCol 1 fun j=>L₀ j 1+b.k.m • L₀ j 5
 let L₂:=M.updateCol 2 fun j=>M j 2+b.k.m • M j 6
 let L:=L₂.updateCol 3 fun j=>L₂ j 3+b.k.m • L₂ j 7
 have eq:L.det=R.det:=by
  have d0:L₀.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 8)≠4) _
  have d1:M.det=L₀.det:=Matrix.det_updateCol_add_smul_self L₀ (by decide:(1:Fin 8)≠5) b.k.m
  have d2:L₂.det=M.det:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 8)≠6) b.k.m
  exact(Matrix.det_updateCol_add_smul_self L₂ (by decide:(3:Fin 8)≠7) b.k.m).trans (d2.trans (d1.trans d0))
 have hl (j:Fin 8)(hj:j≠7):L j=pt (b.A (w j)) (b.β (w j)) (C ((w j)^q)):=by
  funext k
  fin_cases k<;>simp[L,L₂,M,L₀,hr j hj,b.au (hw j),pt,-map_pow]<;>ring
 have d0:L.det≠0:=eq.symm ▸ dn
 let u:F->Fin 8→ℤ:=fun x j=>if j=7 then 0 else if v4 i x b.T=0 then
    min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))) else
    (v4 i x (b.row (w j) (hw j)).E-3*v4 i x (loc (DF.ueZ (b.row (w j) (hw j)).D)))/4
 have paid (x:F)(nt:v4 i x b.T=0):(∑j,u x j)<=v4 i x L.det:=by
  have col:∀j k,GF i x (L j k) ((if k.val<4 then (0:ℤ) else 0)+u x j):=by
   intro j k
   by_cases hj:j=7
   ·simpa [u,hj] using (PY i x (L 7 k))
   rw[hl j hj]
   apply(VP x _ (a4 i x (b.A (w j))) (a4 i x (b.β (w j))) k).weaken
   simp only[u,hj,if_false,nt,if_true,ite_self,zero_add]
   split<;>omega
  have h0:=coX L x 0 0 (u x) col d0
  simpa using h0
 let roots:Fin 8->Finset F:=fun j=>
  let y:=b.row (w j) (hw j)
  let T:=loc (DF.ueZ y.D)
  ((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset)∪(T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 8→ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,u x j
 let V:Finset (Fin 8):=Finset.univ.erase 7
 obtain⟨idx,hidx,EV⟩:=Finset.exists_max_image V gap (by exact ⟨0,by decide⟩)
 have ii:idx≠7:=(Finset.mem_erase.mp hidx).1
 let z:=w idx
 have hz:z∈b.W:=hw idx
 let y:=b.row z hz
 let T:=loc (DF.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have inside (x:F)(ht:0<v4 i x b.T):
    (∀a,a≠7->∃w,∃hw:w∈b.W,L a=pt (b.A w) (b.β w) (C (w^q)) /\
     u x a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ y.D)))/4) /\
    u x idx=(v4 i x y.E-3*v4 i x (loc (DF.ueZ y.D)))/4:=by
  refine⟨?_,(if_neg ii).trans (if_neg (ne_of_gt ht))⟩
  intro a ha
  refine⟨w a,hw a,hl a ha,?_⟩
  have abl:DF.ueZ (b.row (w a) (hw a)).D=DF.ueZ y.D:=by
   unfold DF.ueZ
   rw[show (b.row (w a) (hw a)).D.k=y.D.k from b.orders (w a) (hw a) z hz]
  unfold u
  rw[if_neg ha,if_neg (ne_of_gt ht),abl]
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.octPoint7 hz idx ii (hl idx ii) d0 x (u x) (by simp[u])
   (inside x)
   (fun nt=>⟨paid x nt,le_of_eq (by simp[u,ii,nt,z])⟩))
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=am7 i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=am7 i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=am7 i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[DF.urk] at tr
 have vg:=ajY i R.det G
 have vb:=ajY i b.B G
 have vl:=ajY i r.l G
 have ve:=ajY i y.E G
 have vw:=ajY i (p.BB z) G
 have localbd:=b.cps hz
 let U:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*U+r.l.natDegree<=b.κ+y.E.natDegree+3:=by
  unfold U y
  omega
 have up:4*U+2097163+8*y.D.n3<=8*b.κ:=by
  have joint:=(b.bM1 z hz).joint
  unfold y at *
  omega
 have offsum:=ajY i (loc (off y.σ)) G
 have offset:2*(y.Δ.natDegree:ℤ)+aoO y.σ+4*y.D.n3+5+2*(loc (off y.σ)).natDegree<=2*(b.κ:ℤ):=by
  have sy:=y.w.cap.syz
  rw[<-y.dd2,natDegree_pow,<-y.lh] at sy
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  clear*-sy st
  omega
 obtain⟨g1,g2,g3⟩:=b.iVO nf hz
 have extra:1000*(b.κ:ℤ)+275*(r.l.natDegree:ℤ)<=319678000+1200*(b.row z hz).D.n3:=by
  have st:=b.sameκ z hz
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
  have wr:=b.uty z hz
  have top:=(b.bM1 z hz).aKA.1
  have no:=y.nop63
  have lo:=y.D.hWF_lo
  change 5242875<=y.D.W_F+1 at lo
  change cost y.D+r.l.natDegree=b.κ at st
  unfold ub2.cost at st
  norm_num[wY] at st
  unfold y at no ll lo st
  clear*-st ll wr top no lo
  omega
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 have wu:=(b.W60 hz).2
 have pay:=(b.bM1 z hz).oct781 (b.u6S hz).1 (by positivity) (b.u6S hz).2 offset (b.fvW hz) extra (b.loV hz).2 (by omega) _ g1 g2 g3 U (by unfold y at bu;omega) (by unfold y at up;omega) W (by unfold W;omega)
 let a:Fin 8→ℕ:=fun j=>if j=7 then 3*W else (b.β (w j)).natDegree
 let c:Fin 8→ℕ:=fun k=>if k.val<4 then U-(b.β z).natDegree else 0
 have dg:=bG6 S₀ a c (by
  intro j k
  by_cases hj:j=7
  ·rw[hj];exact (size k).trans (by simp[a,W])
  rw[abl j hj,hr j hj]
  have ub:(b.u (w j)).natDegree<=(b.β (w j)).natDegree+(U-(b.β z).natDegree):=by
   have e:=b.cVn hz (hw j)
   unfold U y
   omega
  apply(ptd _ _ _ _ _ ub (le_refl _) (natDegree_C _) k).trans
  unfold c a;rw[if_neg hj]
  split<;>omega)
 have cost:(∑k,c k)=4*(U-(b.β z).natDegree):=by
  simp only[Fin.sum_univ_succ]
  norm_num[c]
  omega
 rw[cost] at dg
 have gc:(∑j∈V,gap j)<=7*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=V) EV
  simpa [show V.card=7 from by decide] using tmp
 have net:(∑j∈V,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,u x j-3*W:=by
  have tmp:(∑j,((↑(a j):ℤ)-∑x∈G,u x j))=(∑j∈V,gap j)+3*W:=by
   rw[←Finset.sum_erase_add _ _ (Finset.mem_univ (7:Fin 8))]
   have eq₀:((a 7:ℤ)-∑x∈G,u x 7)=3*W:=by simp[a,u]
   rw[eq₀]
   congr 1
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)] at tmp
  push_cast
  omega
 rw[net] at gc
 change _<=7*(((b.β z).natDegree:ℤ)-∑x∈G,u x idx) at gc
 have le:(b.β z).natDegree<=U:=by unfold U y;omega
 unfold y at *
 omega
