import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLines
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
def face (t v db dt du ix j l g q h:ℚ):=
 10000*(t+4194300+4*((db-g)+dt+ix))+40500*(1476740-l-j)+9500*v-
  10000*(4*db+du+4*dt+q+h)
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E extra : ℚ}
 (c:Cost t n m v db dt du ix back j l g boost cut q h ds yy F E extra)
include c
theorem Cost.faceCost (L G:ℚ) (pos:0<=L) :
 Cost t n m v db dt du ix back j L G boost cut q h (db-G) (1476740-L-j) F
  (face t v db dt du ix j L G q h) extra:=by
 refine ⟨by ring_nf;exact le_rfl,c.qDeg,c.sl,c.cut0,c.bt,c.j0,pos,c.spend,?_⟩
 unfold face
 rw [sub_add_cancel]
/-- Every admissible rational shift is dominated at the same lower price.
    The input is the normalized gap g-27l/40. -/
theorem Cost.majorize {p a mark gain ce rate G L:ℚ}
 (ll:L<=l) (lower:40*G+27*l<=40*g+27*L) (hp:2<=p) (pc:p<=22) (ha:70500*p<=a)
 (low:Below n m v db dt ix j L (db-G) (1476740-L-j) F
  (face t v db dt du ix j L G q h) p a mark gain ce rate) :
 Below n m v db dt ix j l ds yy F E p a mark gain ce rate:=by
 have left:0<=120000000000000-800000000000*p:=by linear_combination 800000000000*pc
 have mid:0<=60000000000*p+20000000*(a-70500*p):=by
  linear_combination 60000000000*hp+20000000*ha
 have right:0<=20000000*(100+p):=by linear_combination 20000000*hp
 unfold Below bill at low ⊢
 unfold face at low
 linear_combination low+mul_le_mul_of_nonneg_left c.earn right +
  mul_le_mul_of_nonneg_left c.sDeg left+(mul_le_mul_of_nonneg_left lower left)/40 +
  mul_nonneg mid (sub_nonneg.mpr ll)
end
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ}
 (c:Line t n m v db dt du ix back j l g boost cut q h ds yy F E)
include c in
theorem Line.faceLine {L G:ℚ} (lp:0<=L) (gp:0<=G) :
 Line t n m v db dt du ix back j L G boost cut q h (db-G) (1476740-L-j) F
  (face t v db dt du ix j L G q h):=by
 exact ⟨c.toCost.faceCost L G lp,by rw [add_sub_cancel],c.qn,c.hn,
  by exact le_of_eq (by ring),c.zt,c.zn,c.zm,c.zv,c.zdb,c.zdt,c.zdu,c.zix,
  c.zback,c.zj,lp,gp,c.zboost⟩
include c in
theorem Line.transfer {L G r cl mg den amount head budget:ℚ}
 (large:g<=G) (slope:40*g+27*L<=40*G+27*l)
 (lo:0<=5*cl-2*(40500-r)) (hi:40*(5*cl-2*(40500-r))<=27*(80000-5*mg))
 (rs:r<=40500)
 (price:Purchase n m j L G (face t v db dt du ix j L G q h-r*(1476740-L-j))
  den amount cl mg head budget) :
 Purchase n m j l g (E-r*yy) den amount cl mg head budget:=by
 intro W bound
 obtain ⟨win,room⟩:=price W bound
 refine ⟨?_,room⟩
 unfold face at win
 linear_combination win+2*c.earn+80000*c.dn +
  2*mul_le_mul_of_nonneg_left c.hits (sub_nonneg.mpr rs) +
  (mul_le_mul_of_nonneg_left slope lo+mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr large))/27
theorem frontier {n db c:ℚ} (pos:0<=db) (nn:0<=n)
 (ok : ∃ l g:ℚ,l ≤ n/\0 ≤ g/\c-8100000*l+12000000*g ≤ 0) :
 ∃ L G:ℚ,0 ≤ L/\L ≤ n/\0 ≤ G/\G ≤ db/\c-8100000*L+12000000*G ≤ 0/\
  ∀ l g:ℚ,0 ≤ l->l ≤ n->g ≤ db->c-8100000*l+12000000*g ≤ 0->
   g<=G/\40*g+27*L<=40*G+27*l:=by
 obtain ⟨l,g,ln,gn,le⟩:=ok
 let G:=min db ((8100000*n-c)/12000000)
 let L:=max 0 ((c+12000000*G)/8100000)
 have gp:0<=G:=le_min pos (by linear_combination (le+8100000*ln+12000000*gn)/12000000)
 have gt:G<=(8100000*n-c)/12000000:=min_le_right _ _
 have fee:(c+12000000*G)/8100000<=L:=le_max_right _ _
 refine ⟨L,G,le_max_left _ _,max_le nn (by linear_combination (40/27)*gt),
  gp,min_le_left _ _,by linear_combination 8100000*fee,?_⟩
 intro x y xp xn yd test
 have yg:y<=G:=le_min yd (by linear_combination (test+8100000*xn)/12000000)
 refine ⟨yg,?_⟩
 unfold L
 rcases max_choice (0:ℚ) ((c+12000000*G)/8100000) with z|z <;> rw [z]
 ·linear_combination 40*yg+27*xp
 linear_combination test/300000
end
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
