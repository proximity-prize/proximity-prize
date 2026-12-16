import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Boost87
set_option Elab.async false

/-!
Exact retained pricing tables, allocation 01. Each leaf checks one natural
price and one charge comparison. The dissection proofs need no recursion
over a coordinate range. Prefix cases specify the number of preceding
layers, allowing direct comparison to Part27.rootBox.
-/
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

namespace Koala6979.Proof08
noncomputable section

theorem dualCheck {p:Plan} {a i b j g u v t B J T n:ℕ} (e k:ℕ)
    (c:Duo.paired g u v t B J T n)
    (eq:fee p (cap p b j) e = k)
    (h:10 < e ∧ e ≤ 307 ∧ e ≤ g ∧ u ≤ a ∧ v ≤ i ∧ t ≤ 1 ∧
      B ≤ p.cut.b ∧ J ≤ p.cut.j ∧ T ≤ p.cut.t)
    (hf:Allows p a i k):Covers p a i b j:=by
  intro x y hx hy hb hj _ _ _ _ z hz htop
  obtain ⟨he,hs,hg,hu,hv,ht,hB,hJ,hT⟩:=h
  have hex : Extra p.cut ⟨x,y,z⟩ e :=
    ⟨hs,g,u,v,t,B,J,T,n,c,hg,hu.trans hx,hv.trans hy,ht.trans hz,hB,hJ,hT⟩
  refine ⟨e,cap p b j,he,Or.inl (Or.inr hex),?_,?_⟩
  · exact ⟨hb,hj,htop.trans (min_le_min le_rfl (Nat.div_le_div_right hj))⟩
  · rw [eq]
    exact hf.mono hx hy le_rfl

/-- At index nine the first two top degrees pay at delay fifteen.
The third top degree needs a new order, supplied by the joint projection. -/
theorem ninthCheck {p:Plan} {a b:ℕ} (k l:ℕ)
    (eq₁:fee p ⟨b,9,2⟩ 15 = k) (eq₂:fee p ⟨b,9,3⟩ 16 = l)
    (ha:30 ≤ a)
    (hf:Allows p a 9 k) (hh:Allows p a 9 l) : Covers p a 9 b 9:=by
  intro x y hx hy hb hj _ _ _ _ z hz htop
  obtain rfl : y = 9 := by omega
  by_cases h : z ≤ 2
  · have h15 : 15 ≤ certifiedDelay x 9 p.v :=
      le_trans (by decide : 15 ≤ floor85 9)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨15,⟨b,9,2⟩,by decide,Or.inl (Or.inl h15),⟨hb,le_rfl,h⟩,?_⟩
    rw [eq₁]
    exact hf.mono hx le_rfl le_rfl
  have hex : Extra p.cut ⟨x,9,z⟩ 16 :=
    ⟨by decide,16,30,9,3,0,0,0,1073,Duo.p0,le_rfl,ha.trans hx,le_rfl,
      show 3 ≤ z by omega,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨16,⟨b,9,3⟩,by decide,Or.inl (Or.inr hex),⟨hb,le_rfl,?_⟩,?_⟩
  · exact htop.trans (min_le_right _ _)
  · rw [eq₂]
    exact hh.mono hx le_rfl le_rfl

theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 74 ∧ 10 < e ∧ ((e ≤ floor85 i ∧ (e ≤ 14 ∨ j < 11 ∨ 11 < i)) ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 262 = n)
    (h:300 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i n):Covers p a i b j:=
  EscapeTile h (by rw [eq]; exact hf)

theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

private theorem ufull1:Covers full 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2:Covers full 12 3 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem ufull3:Covers full 1 3 21 6:=
  byTotal 11 ufull1 ufull2
private theorem ufull4:Covers full 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem ufull5:Covers full 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem ufull6:Covers full 12 9 21 10:=
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
private theorem ufull7:Covers full 12 7 21 10:=
  byIndex 8 ufull5 ufull6
private theorem ufull8:Covers full 1 7 21 10:=
  byTotal 11 ufull4 ufull7
private theorem ufull9:Covers full 1 3 21 10:=
  byIndex 6 ufull3 ufull8
private theorem ufull10:Covers full 22 3 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem ufull11:Covers full 28 3 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem ufull12:Covers full 22 3 32 6:=
  byTotal 27 ufull10 ufull11
private theorem ufull13:Covers full 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem ufull14:Covers full 33 5 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem ufull15:Covers full 33 3 42 6:=
  byIndex 4 ufull13 ufull14
private theorem ufull16:Covers full 22 3 42 6:=
  byTotal 32 ufull12 ufull15
private theorem ufull17:Covers full 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem ufull18:Covers full 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem ufull19:Covers full 25 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull20:Covers full 25 10 27 10:=
  checked 15 74740380993871260 rfl (by decide) (by unfold Allows; decide)
private theorem ufull21:Covers full 25 9 27 10:=
  byIndex 9 ufull19 ufull20
private theorem ufull22:Covers full 22 9 27 10:=
  byTotal 24 ufull18 ufull21
private theorem ufull23:Covers full 22 7 27 10:=
  byIndex 8 ufull17 ufull22
private theorem ufull24:Covers full 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull25:Covers full 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem ufull26:Covers full 29 9 29 9:=
  checked 15 74708220371489840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull27:Covers full 28 9 29 9:=
  byTotal 28 ufull25 ufull26
private theorem ufull28:Covers full 30 9 30 9:=
  ninthCheck 44607240688158720 71286284185749581 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)
private theorem ufull29:Covers full 28 9 30 9:=
  byTotal 29 ufull27 ufull28
private theorem ufull30:Covers full 28 10 30 10:=
  byTotal 29 (byTotal 28 (checked 15 77442645185836900 rfl (by decide) (by unfold Allows; decide)) (checked 17 68695636609545034 rfl (by decide) (by unfold Allows; decide))) (checked 20 58480357813954009 rfl (by decide) (by unfold Allows; decide))
private theorem ufull31:Covers full 28 9 30 10:=
  byIndex 9 ufull29 ufull30
private theorem ufull32:Covers full 31 9 32 10:=
  byIndex 9 (ninthCheck 47575374232082840 75935984179113655 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)) (checked 23 52951021172219676 rfl (by decide) (by unfold Allows; decide))
private theorem ufull33:Covers full 28 9 32 10:=
  byTotal 30 ufull31 ufull32
private theorem ufull34:Covers full 28 7 32 10:=
  byIndex 8 ufull24 ufull33
private theorem ufull35:Covers full 22 7 32 10:=
  byTotal 27 ufull23 ufull34
private theorem ufull36:Covers full 33 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull37:Covers full 33 9 42 10:=
  byTotal 37 (byTotal 35 (byIndex 9 (dualCheck 17 76988353157076925 Duo.p2 rfl (by decide) (by unfold Allows; decide)) (checked 29 44473151321352175 rfl (by decide) (by unfold Allows; decide))) (checked 23 61057813748116596 rfl (by decide) (by unfold Allows; decide))) (checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide))
private theorem ufull38:Covers full 33 7 42 10:=
  byIndex 8 ufull36 ufull37
private theorem ufull39:Covers full 22 7 42 10:=
  byTotal 32 ufull35 ufull38
private theorem ufull40:Covers full 22 3 42 10:=
  byIndex 6 ufull16 ufull39
private theorem ufull41:Covers full 1 3 42 10:=
  byTotal 21 ufull9 ufull40
private theorem ufull42:Covers full 1 11 3 12:=
  empty_tile (by decide)
private theorem ufull43:Covers full 4 11 6 11:=
  checked 14 35005152941109403 rfl (by decide) (by unfold Allows; decide)
private theorem ufull44:Covers full 4 12 6 12:=
  checked 15 59728526460329840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull45:Covers full 4 11 6 12:=
  byIndex 11 ufull43 ufull44
private theorem ufull46:Covers full 1 11 6 12:=
  byTotal 3 ufull42 ufull45
private theorem ufull47:Covers full 1 13 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull48:Covers full 1 11 6 14:=
  byIndex 12 ufull46 ufull47
private theorem ufull49:Covers full 7 11 9 11:=
  checked 14 37753485580366014 rfl (by decide) (by unfold Allows; decide)
private theorem ufull50:Covers full 7 12 9 12:=
  checked 15 64206453380302280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull51:Covers full 7 11 9 12:=
  byIndex 11 ufull49 ufull50
private theorem ufull52:Covers full 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull53:Covers full 10 12 11 12:=
  checked 15 67191737993617240 rfl (by decide) (by unfold Allows; decide)
private theorem ufull54:Covers full 10 11 11 12:=
  byIndex 11 ufull52 ufull53
private theorem ufull55:Covers full 7 11 11 12:=
  byTotal 9 ufull51 ufull54
private theorem ufull56:Covers full 7 13 9 14:=
  checked 15 72435814194872880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull57:Covers full 10 13 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull58:Covers full 7 13 11 14:=
  byTotal 9 ufull56 ufull57
private theorem ufull59:Covers full 7 11 11 14:=
  byIndex 12 ufull55 ufull58
private theorem ufull60:Covers full 1 11 11 14:=
  byTotal 6 ufull48 ufull59
private theorem ufull61:Covers full 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull62:Covers full 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull63:Covers full 12 11 14 12:=
  byIndex 11 ufull61 ufull62
private theorem ufull64:Covers full 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull65:Covers full 15 12 16 12:=
  checked 15 76727562525926080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull66:Covers full 15 11 16 12:=
  byIndex 11 ufull64 ufull65
private theorem ufull67:Covers full 12 11 16 12:=
  byTotal 14 ufull63 ufull66
private theorem ufull68:Covers full 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull69:Covers full 17 12 19 12:=
  byTotal 18 (dualCheck 16 79091058433371396 Duo.p1 rfl (by decide) (by unfold Allows; decide)) (checked 17 77279304592513268 rfl (by decide) (by unfold Allows; decide))
private theorem ufull70:Covers full 17 11 19 12:=
  byIndex 11 ufull68 ufull69
private theorem ufull71:Covers full 20 11 21 11:=
  checked 14 68175350491537440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull72:Covers full 20 12 21 12:=
  checked 20 69962545506935350 rfl (by decide) (by unfold Allows; decide)
private theorem ufull73:Covers full 20 11 21 12:=
  byIndex 11 ufull71 ufull72
private theorem ufull74:Covers full 17 11 21 12:=
  byTotal 19 ufull70 ufull73
private theorem ufull75:Covers full 12 11 21 12:=
  byTotal 16 ufull67 ufull74
private theorem ufull76:Covers full 12 13 21 14:=
  byTotal 16 (byTotal 14 (byIndex 13 (checked 15 75784345320874980 rfl (by decide) (by unfold Allows; decide)) (checked 26 41686448205996667 rfl (by decide) (by unfold Allows; decide))) (checked 20 60210739164273628 rfl (by decide) (by unfold Allows; decide))) (checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide))
private theorem ufull77:Covers full 12 11 21 14:=
  byIndex 12 ufull75 ufull76
private theorem ufull78:Covers full 1 11 21 14:=
  byTotal 11 ufull60 ufull77
private theorem ufull79:Covers full 1 15 3 16:=
  empty_tile (by decide)
private theorem ufull80:Covers full 4 15 6 16:=
  byIndex 15 (byTotal 5 (byTotal 4 (empty_tile (by decide)) (checked 20 76471964113720658 rfl (by decide) (by unfold Allows; decide))) (checked 23 66400400405062968 rfl (by decide) (by unfold Allows; decide))) (checked 33 46796096994268168 rfl (by decide) (by unfold Allows; decide))
private theorem ufull81:Covers full 1 15 6 16:=
  byTotal 3 ufull79 ufull80
private theorem ufull82:Covers full 1 17 6 18:=
  checked 38 63197459587630779 rfl (by decide) (by unfold Allows; decide)
private theorem ufull83:Covers full 1 15 6 18:=
  byIndex 16 ufull81 ufull82
private theorem ufull84:Covers full 7 15 11 18:=
  byIndex 16 (checked 26 67122000029047210 rfl (by decide) (by unfold Allows; decide)) (checked 54 47321389044612244 rfl (by decide) (by unfold Allows; decide))
private theorem ufull85:Covers full 1 15 11 18:=
  byTotal 6 ufull83 ufull84
private theorem ufull86:Covers full 12 15 21 18:=
  checked 41 74114482965566286 rfl (by decide) (by unfold Allows; decide)
private theorem ufull87:Covers full 1 15 21 18:=
  byTotal 11 ufull85 ufull86
private theorem ufull88:Covers full 1 11 21 18:=
  byIndex 14 ufull78 ufull87
private theorem ufull89:Covers full 22 11 24 12:=
  byIndex 11 (checked 14 77620247941621680 rfl (by decide) (by unfold Allows; decide)) (checked 26 58719251634868424 rfl (by decide) (by unfold Allows; decide))
private theorem ufull90:Covers full 25 11 27 12:=
  byIndex 11 (checked 20 56336270547574418 rfl (by decide) (by unfold Allows; decide)) (checked 35 47241321924563955 rfl (by decide) (by unfold Allows; decide))
private theorem ufull91:Covers full 22 11 27 12:=
  byTotal 24 ufull89 ufull90
private theorem ufull92:Covers full 22 13 27 14:=
  checked 41 44196838497959810 rfl (by decide) (by unfold Allows; decide)
private theorem ufull93:Covers full 22 11 27 14:=
  byIndex 12 ufull91 ufull92
private theorem ufull94:Covers full 28 11 32 14:=
  checked 29 76062115306980092 rfl (by decide) (by unfold Allows; decide)
private theorem ufull95:Covers full 22 11 32 14:=
  byTotal 27 ufull93 ufull94
private theorem ufull96:Covers full 33 11 42 14:=
  checked 44 62777689465841502 rfl (by decide) (by unfold Allows; decide)
private theorem ufull97:Covers full 22 11 42 14:=
  byTotal 32 ufull95 ufull96
private theorem ufull98:Covers full 22 15 42 18:=
  checked 66 84594365462998194 rfl (by decide) (by unfold Allows; decide)
private theorem ufull99:Covers full 22 11 42 18:=
  byIndex 14 ufull97 ufull98
private theorem ufull100:Covers full 1 11 42 18:=
  byTotal 21 ufull88 ufull99
private theorem ufull101:Covers full 1 3 42 18:=
  byIndex 10 ufull41 ufull100
private theorem ufull102:Covers full 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem ufull103:Covers full 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem ufull104:Covers full 43 3 48 6:=
  byIndex 4 ufull102 ufull103
private theorem ufull105:Covers full 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem ufull106:Covers full 49 5 53 6:=
  checked 14 64964348440481541 rfl (by decide) (by unfold Allows; decide)
private theorem ufull107:Covers full 49 3 53 6:=
  byIndex 4 ufull105 ufull106
private theorem ufull108:Covers full 43 3 53 6:=
  byTotal 48 ufull104 ufull107
private theorem ufull109:Covers full 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem ufull110:Covers full 54 5 63 6:=
  checked 17 60639747138152640 rfl (by decide) (by unfold Allows; decide)
private theorem ufull111:Covers full 54 3 63 6:=
  byIndex 4 ufull109 ufull110
private theorem ufull112:Covers full 43 3 63 6:=
  byTotal 53 ufull108 ufull111
private theorem ufull113:Covers full 43 7 48 10:=
  byIndex 8 (checked 14 71488610342554429 rfl (by decide) (by unfold Allows; decide)) (checked 44 38484271909799912 rfl (by decide) (by unfold Allows; decide))
private theorem ufull114:Covers full 49 7 53 10:=
  checked 33 57999699993991160 rfl (by decide) (by unfold Allows; decide)
private theorem ufull115:Covers full 43 7 53 10:=
  byTotal 48 ufull113 ufull114
private theorem ufull116:Covers full 54 7 63 10:=
  checked 47 46915061428536627 rfl (by decide) (by unfold Allows; decide)
private theorem ufull117:Covers full 43 7 63 10:=
  byTotal 53 ufull115 ufull116
private theorem ufull118:Covers full 43 3 63 10:=
  byIndex 6 ufull112 ufull117
private theorem ufull119:Covers full 64 3 84 6:=
  byTotal 74 (checked 17 71195710695132925 rfl (by decide) (by unfold Allows; decide)) (checked 49 24588882104797846 rfl (by decide) (by unfold Allows; decide))
private theorem ufull120:Covers full 64 7 84 10:=
  checked 71 40371077635749307 rfl (by decide) (by unfold Allows; decide)
private theorem ufull121:Covers full 64 3 84 10:=
  byIndex 6 ufull119 ufull120
private theorem ufull122:Covers full 43 3 84 10:=
  byTotal 63 ufull118 ufull121
private theorem ufull123:Covers full 43 11 63 14:=
  checked 69 57970497505262756 rfl (by decide) (by unfold Allows; decide)
private theorem ufull124:Covers full 43 15 63 18:=
  checked 105 77136358523588894 rfl (by decide) (by unfold Allows; decide)
private theorem ufull125:Covers full 43 11 63 18:=
  byIndex 14 ufull123 ufull124
private theorem ufull126:Covers full 64 11 84 18:=
  checked 107 100061270333108155 rfl (by decide) (by unfold Allows; decide)
private theorem ufull127:Covers full 43 11 84 18:=
  byTotal 63 ufull125 ufull126
private theorem ufull128:Covers full 43 3 84 18:=
  byIndex 10 ufull122 ufull127
private theorem ufull129:Covers full 1 3 84 18:=
  byTotal 42 ufull101 ufull128
private theorem ufull130:Covers full 1 19 21 26:=
  byIndex 22 (checked 64 71910568902381021 rfl (by decide) (by unfold Allows; decide)) (checked 102 65141622309725081 rfl (by decide) (by unfold Allows; decide))
private theorem ufull131:Covers full 22 19 42 26:=
  checked 104 101294152700561341 rfl (by decide) (by unfold Allows; decide)
private theorem ufull132:Covers full 1 19 42 26:=
  byTotal 21 ufull130 ufull131
private theorem ufull133:Covers full 1 27 42 34:=
  byTotal 21 (checked 129 117859316683869255 rfl (by decide) (by unfold Allows; decide)) (checked 150 131144406625328093 rfl (by decide) (by unfold Allows; decide))
private theorem ufull134:Covers full 1 19 42 34:=
  byIndex 26 ufull132 ufull133
private theorem ufull135:Covers full 43 19 63 26:=
  checked 131 117130664142474731 rfl (by decide) (by unfold Allows; decide)
private theorem ufull136:Covers full 64 19 84 26:=
  checked 152 132582151662529098 rfl (by decide) (by unfold Allows; decide)
private theorem ufull137:Covers full 43 19 84 26:=
  byTotal 63 ufull135 ufull136
private theorem ufull138:Covers full 43 27 63 34:=
  checked 166 171666918185695219 rfl (by decide) (by unfold Allows; decide)
private theorem ufull139:Covers full 64 27 84 34:=
  byIndex 30 (checked 178 168833981813559395 rfl (by decide) (by unfold Allows; decide)) (checked 188 198298311106018441 rfl (by decide) (by unfold Allows; decide))
private theorem ufull140:Covers full 43 27 84 34:=
  byTotal 63 ufull138 ufull139
private theorem ufull141:Covers full 43 19 84 34:=
  byIndex 26 ufull137 ufull140
private theorem ufull142:Covers full 1 19 84 34:=
  byTotal 42 ufull134 ufull141
private theorem ufull143:Covers full 1 3 84 34:=
  byIndex 18 ufull129 ufull142
private theorem ufull144:Covers full 85 3 126 10:=
  checked 73 58673920456880506 rfl (by decide) (by unfold Allows; decide)
private theorem ufull145:Covers full 85 11 126 18:=
  checked 133 119102301577827769 rfl (by decide) (by unfold Allows; decide)
private theorem ufull146:Covers full 85 3 126 18:=
  byIndex 10 ufull144 ufull145
private theorem ufull147:Covers full 127 3 167 10:=
  checked 136 40877356499464137 rfl (by decide) (by unfold Allows; decide)
private theorem ufull148:Covers full 127 11 167 18:=
  checked 168 123874830782740037 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 127 3 167 18:=
  byIndex 10 ufull147 ufull148
private theorem ufull150:Covers full 85 3 167 18:=
  byTotal 126 ufull146 ufull149
private theorem ufull151:Covers full 85 19 126 26:=
  checked 167 178529096174859608 rfl (by decide) (by unfold Allows; decide)
private theorem ufull152:Covers full 85 27 105 30:=
  checked 189 196758449765309651 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 85 31 105 34:=
  checked 197 233962203324528364 rfl (by decide) (by unfold Allows; decide)
private theorem ufull154:Covers full 85 27 105 34:=
  byIndex 30 ufull152 ufull153
private theorem ufull155:Covers full 106 27 126 30:=
  checked 197 224990703584135547 rfl (by decide) (by unfold Allows; decide)
private theorem ufull156:Covers full 106 31 126 34:=
  byTotal 116 (checked 204 248495687073661350 rfl (by decide) (by unfold Allows; decide)) (checked 207 265157584976978401 rfl (by decide) (by unfold Allows; decide))
private theorem ufull157:Covers full 106 27 126 34:=
  byIndex 30 ufull155 ufull156
private theorem ufull158:Covers full 85 27 126 34:=
  byTotal 105 ufull154 ufull157
private theorem ufull159:Covers full 85 19 126 34:=
  byIndex 26 ufull151 ufull158
private theorem ufull160:Covers full 127 19 167 26:=
  checked 189 207398066132334707 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 127 27 147 30:=
  checked 204 252235429523865657 rfl (by decide) (by unfold Allows; decide)
private theorem ufull162:Covers full 127 31 137 34:=
  byTotal 132 (checked 210 273327806161363242 rfl (by decide) (by unfold Allows; decide)) (checked 211 281976504769956838 rfl (by decide) (by unfold Allows; decide))
private theorem ufull163:Covers full 138 31 147 34:=
  byIndex 32 (checked 213 252242814508815609 rfl (by decide) (by unfold Allows; decide)) (checked 215 296205788800229645 rfl (by decide) (by unfold Allows; decide))
private theorem ufull164:Covers full 127 31 147 34:=
  byTotal 137 ufull162 ufull163
private theorem ufull165:Covers full 127 27 147 34:=
  byIndex 30 ufull161 ufull164
private theorem ufull166:Covers full 148 27 167 30:=
  checked 210 277365595767133875 rfl (by decide) (by unfold Allows; decide)
private theorem ufull167:Covers full 148 31 167 34:=
  extraCheck 274458130087428608 rfl (by decide) (by unfold Allows; decide)
private theorem ufull168:Covers full 148 27 167 34:=
  byIndex 30 ufull166 ufull167
private theorem ufull169:Covers full 127 27 167 34:=
  byTotal 147 ufull165 ufull168
private theorem ufull170:Covers full 127 19 167 34:=
  byIndex 26 ufull160 ufull169
private theorem ufull171:Covers full 85 19 167 34:=
  byTotal 126 ufull159 ufull170
private theorem ufull172:Covers full 85 3 167 34:=
  byIndex 18 ufull150 ufull171
private theorem ufull173:Covers full 1 3 167 34:=
  byTotal 84 ufull143 ufull172
private theorem ufull174:Covers full 1 35 21 42:=
  checked 164 176253385608958184 rfl (by decide) (by unfold Allows; decide)
private theorem ufull175:Covers full 22 35 42 42:=
  checked 177 189560697676005966 rfl (by decide) (by unfold Allows; decide)
private theorem ufull176:Covers full 1 35 42 42:=
  byTotal 21 ufull174 ufull175
private theorem ufull177:Covers full 1 43 21 50:=
  byIndex 46 (checked 187 190721027861637614 rfl (by decide) (by unfold Allows; decide)) (checked 195 222858069631018995 rfl (by decide) (by unfold Allows; decide))
private theorem ufull178:Covers full 22 43 42 50:=
  byIndex 46 (checked 195 210317892090261368 rfl (by decide) (by unfold Allows; decide)) (checked 202 245254885619829952 rfl (by decide) (by unfold Allows; decide))
private theorem ufull179:Covers full 1 43 42 50:=
  byTotal 21 ufull177 ufull178
private theorem ufull180:Covers full 1 35 42 50:=
  byIndex 42 ufull176 ufull179
private theorem ufull181:Covers full 43 35 63 38:=
  checked 188 184373186627630553 rfl (by decide) (by unfold Allows; decide)
private theorem ufull182:Covers full 43 39 63 42:=
  checked 196 234946749023564746 rfl (by decide) (by unfold Allows; decide)
private theorem ufull183:Covers full 43 35 63 42:=
  byIndex 38 ufull181 ufull182
private theorem ufull184:Covers full 64 35 84 38:=
  checked 196 231280999995911166 rfl (by decide) (by unfold Allows; decide)
private theorem ufull185:Covers full 64 39 74 42:=
  checked 203 262919154707523400 rfl (by decide) (by unfold Allows; decide)
private theorem ufull186:Covers full 75 39 84 40:=
  checked 206 254356300555704788 rfl (by decide) (by unfold Allows; decide)
private theorem ufull187:Covers full 75 41 84 42:=
  byTotal 79 (checked 209 271234634711533495 rfl (by decide) (by unfold Allows; decide)) (checked 211 284446339229072693 rfl (by decide) (by unfold Allows; decide))
private theorem ufull188:Covers full 75 39 84 42:=
  byIndex 40 ufull186 ufull187
private theorem ufull189:Covers full 64 39 84 42:=
  byTotal 74 ufull185 ufull188
private theorem ufull190:Covers full 64 35 84 42:=
  byIndex 38 ufull184 ufull189
private theorem ufull191:Covers full 43 35 84 42:=
  byTotal 63 ufull183 ufull190
private theorem ufull192:Covers full 43 43 63 46:=
  checked 203 266118293749957002 rfl (by decide) (by unfold Allows; decide)
private theorem ufull193:Covers full 43 47 53 50:=
  checked 209 257069684505026989 rfl (by decide) (by unfold Allows; decide)
private theorem ufull194:Covers full 54 47 63 50:=
  checked 212 295646039510093220 rfl (by decide) (by unfold Allows; decide)
private theorem ufull195:Covers full 43 47 63 50:=
  byTotal 53 ufull193 ufull194
private theorem ufull196:Covers full 43 43 63 50:=
  byIndex 46 ufull192 ufull195
private theorem ufull197:Covers full 64 43 69 46:=
  checked 209 280696303703717367 rfl (by decide) (by unfold Allows; decide)
private theorem ufull198:Covers full 70 43 74 46:=
  byIndex 44 (checked 211 261099391133772306 rfl (by decide) (by unfold Allows; decide)) (checked 213 293602801938624248 rfl (by decide) (by unfold Allows; decide))
private theorem ufull199:Covers full 64 43 74 46:=
  byTotal 69 ufull197 ufull198
private theorem ufull200:Covers full 75 43 84 44:=
  checked 212 292334518484075191 rfl (by decide) (by unfold Allows; decide)
private theorem ufull201:Covers full 75 45 84 46:=
  extraCheck 267655938592284636 rfl (by decide) (by unfold Allows; decide)
private theorem ufull202:Covers full 75 43 84 46:=
  byIndex 44 ufull200 ufull201
private theorem ufull203:Covers full 64 43 84 46:=
  byTotal 74 ufull199 ufull202
private theorem ufull204:Covers full 64 47 69 50:=
  byIndex 48 (byTotal 66 (checked 214 296796990983056938 rfl (by decide) (by unfold Allows; decide)) (checked 215 307560573422612212 rfl (by decide) (by unfold Allows; decide))) (checked 216 314977570926543835 rfl (by decide) (by unfold Allows; decide))
private theorem ufull205:Covers full 70 47 74 50:=
  extraCheck 276089020201315824 rfl (by decide) (by unfold Allows; decide)
private theorem ufull206:Covers full 64 47 74 50:=
  byTotal 69 ufull204 ufull205
private theorem ufull207:Covers full 75 47 84 50:=
  extraCheck 310195843558744099 rfl (by decide) (by unfold Allows; decide)
private theorem ufull208:Covers full 64 47 84 50:=
  byTotal 74 ufull206 ufull207
private theorem ufull209:Covers full 64 43 84 50:=
  byIndex 46 ufull203 ufull208
private theorem ufull210:Covers full 43 43 84 50:=
  byTotal 63 ufull196 ufull209
private theorem ufull211:Covers full 43 35 84 50:=
  byIndex 42 ufull191 ufull210
private theorem ufull212:Covers full 1 35 84 50:=
  byTotal 42 ufull180 ufull211
private theorem ufull213:Covers full 1 51 11 54:=
  empty_tile (by decide)
private theorem ufull214:Covers full 12 51 21 54:=
  byIndex 52 (checked 206 245708838319225540 rfl (by decide) (by unfold Allows; decide)) (checked 208 281404885316543290 rfl (by decide) (by unfold Allows; decide))
private theorem ufull215:Covers full 1 51 21 54:=
  byTotal 11 ufull213 ufull214
private theorem ufull216:Covers full 1 55 11 58:=
  empty_tile (by decide)
private theorem ufull217:Covers full 12 55 21 56:=
  checked 211 286239592924157591 rfl (by decide) (by unfold Allows; decide)
private theorem ufull218:Covers full 12 57 16 58:=
  empty_tile (by decide)
private theorem ufull219:Covers full 17 57 21 58:=
  extraCheck 263735208317001643 rfl (by decide) (by unfold Allows; decide)
private theorem ufull220:Covers full 12 57 21 58:=
  byTotal 16 ufull218 ufull219
private theorem ufull221:Covers full 12 55 21 58:=
  byIndex 56 ufull217 ufull220
private theorem ufull222:Covers full 1 55 21 58:=
  byTotal 11 ufull216 ufull221
private theorem ufull223:Covers full 1 51 21 58:=
  byIndex 54 ufull215 ufull222
private theorem ufull224:Covers full 22 51 27 54:=
  byIndex 52 (checked 208 252778698371564421 rfl (by decide) (by unfold Allows; decide)) (checked 211 287806610067582842 rfl (by decide) (by unfold Allows; decide))
private theorem ufull225:Covers full 28 51 32 54:=
  byIndex 52 (checked 210 258149350993449151 rfl (by decide) (by unfold Allows; decide)) (checked 213 293699616178708468 rfl (by decide) (by unfold Allows; decide))
private theorem ufull226:Covers full 22 51 32 54:=
  byTotal 27 ufull224 ufull225
private theorem ufull227:Covers full 33 51 42 52:=
  checked 211 272459041512454376 rfl (by decide) (by unfold Allows; decide)
private theorem ufull228:Covers full 33 53 42 54:=
  checked 214 309493878694179491 rfl (by decide) (by unfold Allows; decide)
private theorem ufull229:Covers full 33 51 42 54:=
  byIndex 52 ufull227 ufull228
private theorem ufull230:Covers full 22 51 42 54:=
  byTotal 32 ufull226 ufull229
private theorem ufull231:Covers full 22 55 27 56:=
  checked 214 292481557973415334 rfl (by decide) (by unfold Allows; decide)
private theorem ufull232:Covers full 22 57 27 58:=
  extraCheck 273095201969035654 rfl (by decide) (by unfold Allows; decide)
private theorem ufull233:Covers full 22 55 27 58:=
  byIndex 56 ufull231 ufull232
private theorem ufull234:Covers full 28 55 32 58:=
  extraCheck 280895196679063997 rfl (by decide) (by unfold Allows; decide)
private theorem ufull235:Covers full 22 55 32 58:=
  byTotal 27 ufull233 ufull234
private theorem ufull236:Covers full 33 55 42 58:=
  extraCheck 296495186099120683 rfl (by decide) (by unfold Allows; decide)
private theorem ufull237:Covers full 22 55 42 58:=
  byTotal 32 ufull235 ufull236
private theorem ufull238:Covers full 22 51 42 58:=
  byIndex 54 ufull230 ufull237
private theorem ufull239:Covers full 1 51 42 58:=
  byTotal 21 ufull223 ufull238
private theorem ufull240:Covers full 1 59 11 62:=
  empty_tile (by decide)
private theorem ufull241:Covers full 12 59 21 62:=
  extraCheck 309463339534194892 rfl (by decide) (by unfold Allows; decide)
private theorem ufull242:Covers full 1 59 21 62:=
  byTotal 11 ufull240 ufull241
private theorem ufull243:Covers full 1 63 11 66:=
  empty_tile (by decide)
private theorem ufull244:Covers full 12 63 16 64:=
  empty_tile (by decide)
private theorem ufull245:Covers full 17 63 19 64:=
  empty_tile (by decide)
private theorem ufull246:Covers full 20 63 21 64:=
  empty_tile (by decide)
private theorem ufull247:Covers full 17 63 21 64:=
  byTotal 19 ufull245 ufull246
private theorem ufull248:Covers full 12 63 21 64:=
  byTotal 16 ufull244 ufull247
private theorem ufull249:Covers full 12 65 21 66:=
  empty_tile (by decide)
private theorem ufull250:Covers full 12 63 21 66:=
  byIndex 64 ufull248 ufull249
private theorem ufull251:Covers full 1 63 21 66:=
  byTotal 11 ufull243 ufull250
private theorem ufull252:Covers full 1 59 21 66:=
  byIndex 62 ufull242 ufull251
private theorem ufull253:Covers full 22 59 32 62:=
  extraCheck 328477156952154071 rfl (by decide) (by unfold Allows; decide)
private theorem ufull254:Covers full 33 59 42 60:=
  extraCheck 336969335541831797 rfl (by decide) (by unfold Allows; decide)
private theorem ufull255:Covers full 33 61 42 62:=
  empty_tile (by decide)
private theorem ufull256:Covers full 33 59 42 62:=
  byIndex 60 ufull254 ufull255
private theorem ufull257:Covers full 22 59 42 62:=
  byTotal 32 ufull253 ufull256
private theorem ufull258:Covers full 22 63 42 66:=
  empty_tile (by decide)
private theorem ufull259:Covers full 22 59 42 66:=
  byIndex 62 ufull257 ufull258
private theorem ufull260:Covers full 1 59 42 66:=
  byTotal 21 ufull252 ufull259
private theorem ufull261:Covers full 1 51 42 66:=
  byIndex 58 ufull239 ufull260
private theorem ufull262:Covers full 43 51 48 52:=
  checked 214 277783031383689250 rfl (by decide) (by unfold Allows; decide)
private theorem ufull263:Covers full 43 53 48 54:=
  extraCheck 260536609299759573 rfl (by decide) (by unfold Allows; decide)
private theorem ufull264:Covers full 43 51 48 54:=
  byIndex 52 ufull262 ufull263
private theorem ufull265:Covers full 49 51 53 54:=
  extraCheck 267537167228221145 rfl (by decide) (by unfold Allows; decide)
private theorem ufull266:Covers full 43 51 53 54:=
  byTotal 48 ufull264 ufull265
private theorem ufull267:Covers full 54 51 63 54:=
  extraCheck 297423305766382072 rfl (by decide) (by unfold Allows; decide)
private theorem ufull268:Covers full 43 51 63 54:=
  byTotal 53 ufull266 ufull267
private theorem ufull269:Covers full 43 55 53 58:=
  extraCheck 313655174461183037 rfl (by decide) (by unfold Allows; decide)
private theorem ufull270:Covers full 54 55 63 58:=
  extraCheck 337739240946881356 rfl (by decide) (by unfold Allows; decide)
private theorem ufull271:Covers full 43 55 63 58:=
  byTotal 53 ufull269 ufull270
private theorem ufull272:Covers full 43 51 63 58:=
  byIndex 54 ufull268 ufull271
private theorem ufull273:Covers full 64 51 69 54:=
  extraCheck 322625111637987643 rfl (by decide) (by unfold Allows; decide)
private theorem ufull274:Covers full 70 51 74 52:=
  extraCheck 308871175960024760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull275:Covers full 70 53 74 54:=
  empty_tile (by decide)
private theorem ufull276:Covers full 70 51 74 54:=
  byIndex 52 ufull274 ufull275
private theorem ufull277:Covers full 64 51 74 54:=
  byTotal 69 ufull273 ufull276
private theorem ufull278:Covers full 75 51 79 52:=
  extraCheck 327848219325039490 rfl (by decide) (by unfold Allows; decide)
private theorem ufull279:Covers full 80 51 84 52:=
  empty_tile (by decide)
private theorem ufull280:Covers full 75 51 84 52:=
  byTotal 79 ufull278 ufull279
private theorem ufull281:Covers full 75 53 84 54:=
  empty_tile (by decide)
private theorem ufull282:Covers full 75 51 84 54:=
  byIndex 52 ufull280 ufull281
private theorem ufull283:Covers full 64 51 84 54:=
  byTotal 74 ufull277 ufull282
private theorem ufull284:Covers full 64 55 84 58:=
  empty_tile (by decide)
private theorem ufull285:Covers full 64 51 84 58:=
  byIndex 54 ufull283 ufull284
private theorem ufull286:Covers full 43 51 84 58:=
  byTotal 63 ufull272 ufull285
private theorem ufull287:Covers full 43 59 84 66:=
  empty_tile (by decide)
private theorem ufull288:Covers full 43 51 84 66:=
  byIndex 58 ufull286 ufull287
private theorem ufull289:Covers full 1 51 84 66:=
  byTotal 42 ufull261 ufull288
private theorem ufull290:Covers full 1 35 84 66:=
  byIndex 50 ufull212 ufull289
private theorem ufull291:Covers full 85 35 95 38:=
  checked 203 250760005044647426 rfl (by decide) (by unfold Allows; decide)
private theorem ufull292:Covers full 96 35 105 38:=
  checked 207 270418757217206167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull293:Covers full 85 35 105 38:=
  byTotal 95 ufull291 ufull292
private theorem ufull294:Covers full 85 39 90 40:=
  checked 209 267461116407118717 rfl (by decide) (by unfold Allows; decide)
private theorem ufull295:Covers full 85 41 90 42:=
  byTotal 87 (checked 212 292531774378420345 rfl (by decide) (by unfold Allows; decide)) (byIndex 41 (checked 213 266882222573156621 rfl (by decide) (by unfold Allows; decide)) (checked 214 299115844220533574 rfl (by decide) (by unfold Allows; decide)))
private theorem ufull296:Covers full 85 39 90 42:=
  byIndex 40 ufull294 ufull295
private theorem ufull297:Covers full 91 39 95 40:=
  checked 211 278762215316098279 rfl (by decide) (by unfold Allows; decide)
private theorem ufull298:Covers full 91 41 93 42:=
  byIndex 41 (checked 213 275264732427558451 rfl (by decide) (by unfold Allows; decide)) (checked 215 307017667056487340 rfl (by decide) (by unfold Allows; decide))
private theorem ufull299:Covers full 94 41 95 42:=
  byIndex 41 (checked 214 279522015115656544 rfl (by decide) (by unfold Allows; decide)) (extraCheck 256385895519705807 rfl (by decide) (by unfold Allows; decide))
private theorem ufull300:Covers full 91 41 95 42:=
  byTotal 93 ufull298 ufull299
private theorem ufull301:Covers full 91 39 95 42:=
  byIndex 40 ufull297 ufull300
private theorem ufull302:Covers full 85 39 95 42:=
  byTotal 90 ufull296 ufull301
private theorem ufull303:Covers full 96 39 105 40:=
  byTotal 100 (checked 212 291234887998231715 rfl (by decide) (by unfold Allows; decide)) (byTotal 103 (checked 213 298092486072188668 rfl (by decide) (by unfold Allows; decide)) (checked 214 302149963969253151 rfl (by decide) (by unfold Allows; decide)))
private theorem ufull304:Covers full 96 41 105 42:=
  extraCheck 281795191342649591 rfl (by decide) (by unfold Allows; decide)
private theorem ufull305:Covers full 96 39 105 42:=
  byIndex 40 ufull303 ufull304
private theorem ufull306:Covers full 85 39 105 42:=
  byTotal 95 ufull302 ufull305
private theorem ufull307:Covers full 85 35 105 42:=
  byIndex 38 ufull293 ufull306
private theorem ufull308:Covers full 106 35 111 38:=
  checked 209 282395542477370882 rfl (by decide) (by unfold Allows; decide)
private theorem ufull309:Covers full 112 35 116 38:=
  byIndex 36 (checked 211 281149805792371227 rfl (by decide) (by unfold Allows; decide)) (checked 214 287583860104401365 rfl (by decide) (by unfold Allows; decide))
private theorem ufull310:Covers full 106 35 116 38:=
  byTotal 111 ufull308 ufull309
private theorem ufull311:Covers full 117 35 126 36:=
  byTotal 121 (checked 212 291371667265412456 rfl (by decide) (by unfold Allows; decide)) (byTotal 124 (checked 214 295484311709317517 rfl (by decide) (by unfold Allows; decide)) (checked 214 300067285839474840 rfl (by decide) (by unfold Allows; decide)))
private theorem ufull312:Covers full 117 37 126 38:=
  extraCheck 253643320252545409 rfl (by decide) (by unfold Allows; decide)
private theorem ufull313:Covers full 117 35 126 38:=
  byIndex 36 ufull311 ufull312
private theorem ufull314:Covers full 106 35 126 38:=
  byTotal 116 ufull310 ufull313
private theorem ufull315:Covers full 106 39 111 42:=
  extraCheck 297040768836415861 rfl (by decide) (by unfold Allows; decide)
private theorem ufull316:Covers full 112 39 116 42:=
  extraCheck 309745416747887753 rfl (by decide) (by unfold Allows; decide)
private theorem ufull317:Covers full 106 39 116 42:=
  byTotal 111 ufull315 ufull316
private theorem ufull318:Covers full 117 39 126 40:=
  extraCheck 292945775220914122 rfl (by decide) (by unfold Allows; decide)
private theorem ufull319:Covers full 117 41 121 42:=
  extraCheck 322450064659359645 rfl (by decide) (by unfold Allows; decide)
private theorem ufull320:Covers full 122 41 124 42:=
  extraCheck 330072853406242780 rfl (by decide) (by unfold Allows; decide)
private theorem ufull321:Covers full 125 41 126 41:=
  extraCheck 297950546615658306 rfl (by decide) (by unfold Allows; decide)
private theorem ufull322:Covers full 125 42 126 42:=
  empty_tile (by decide)
private theorem ufull323:Covers full 125 41 126 42:=
  byIndex 41 ufull321 ufull322
private theorem ufull324:Covers full 122 41 126 42:=
  byTotal 124 ufull320 ufull323
private theorem ufull325:Covers full 117 41 126 42:=
  byTotal 121 ufull319 ufull324
private theorem ufull326:Covers full 117 39 126 42:=
  byIndex 40 ufull318 ufull325
private theorem ufull327:Covers full 106 39 126 42:=
  byTotal 116 ufull317 ufull326
private theorem ufull328:Covers full 106 35 126 42:=
  byIndex 38 ufull314 ufull327
private theorem ufull329:Covers full 85 35 126 42:=
  byTotal 105 ufull307 ufull328
private theorem ufull330:Covers full 85 43 95 46:=
  extraCheck 300215512557997731 rfl (by decide) (by unfold Allows; decide)
private theorem ufull331:Covers full 96 43 105 44:=
  extraCheck 290947183315060127 rfl (by decide) (by unfold Allows; decide)
private theorem ufull332:Covers full 96 45 100 46:=
  extraCheck 315015318906049138 rfl (by decide) (by unfold Allows; decide)
private theorem ufull333:Covers full 101 45 105 46:=
  extraCheck 329815125254100545 rfl (by decide) (by unfold Allows; decide)
private theorem ufull334:Covers full 96 45 105 46:=
  byTotal 100 ufull332 ufull333
private theorem ufull335:Covers full 96 43 105 46:=
  byIndex 44 ufull331 ufull334
private theorem ufull336:Covers full 85 43 105 46:=
  byTotal 95 ufull330 ufull335
private theorem ufull337:Covers full 85 47 90 48:=
  extraCheck 321442381632336730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull338:Covers full 85 49 90 50:=
  extraCheck 330659937573201064 rfl (by decide) (by unfold Allows; decide)
private theorem ufull339:Covers full 85 47 90 50:=
  byIndex 48 ufull337 ufull338
private theorem ufull340:Covers full 91 47 93 48:=
  extraCheck 331398661432216169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull341:Covers full 94 47 95 47:=
  extraCheck 304719743759732032 rfl (by decide) (by unfold Allows; decide)
private theorem ufull342:Covers full 94 48 95 48:=
  extraCheck 338036181298802463 rfl (by decide) (by unfold Allows; decide)
private theorem ufull343:Covers full 94 47 95 48:=
  byIndex 47 ufull341 ufull342
private theorem ufull344:Covers full 91 47 95 48:=
  byTotal 93 ufull340 ufull343
private theorem ufull345:Covers full 91 49 95 50:=
  empty_tile (by decide)
private theorem ufull346:Covers full 91 47 95 50:=
  byIndex 48 ufull344 ufull345
private theorem ufull347:Covers full 85 47 95 50:=
  byTotal 90 ufull339 ufull346
private theorem ufull348:Covers full 96 47 98 47:=
  extraCheck 313728868614378313 rfl (by decide) (by unfold Allows; decide)
private theorem ufull349:Covers full 96 48 98 48:=
  empty_tile (by decide)
private theorem ufull350:Covers full 96 47 98 48:=
  byIndex 47 ufull348 ufull349
private theorem ufull351:Covers full 99 47 100 47:=
  extraCheck 319734951850809167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull352:Covers full 99 48 100 48:=
  empty_tile (by decide)
private theorem ufull353:Covers full 99 47 100 48:=
  byIndex 47 ufull351 ufull352
private theorem ufull354:Covers full 96 47 100 48:=
  byTotal 98 ufull350 ufull353
private theorem ufull355:Covers full 101 47 105 48:=
  empty_tile (by decide)
private theorem ufull356:Covers full 96 47 105 48:=
  byTotal 100 ufull354 ufull355
private theorem ufull357:Covers full 96 49 105 50:=
  empty_tile (by decide)
private theorem ufull358:Covers full 96 47 105 50:=
  byIndex 48 ufull356 ufull357
private theorem ufull359:Covers full 85 47 105 50:=
  byTotal 95 ufull347 ufull358
private theorem ufull360:Covers full 85 43 105 50:=
  byIndex 46 ufull336 ufull359
private theorem ufull361:Covers full 106 43 111 44:=
  extraCheck 306675154760651807 rfl (by decide) (by unfold Allows; decide)
private theorem ufull362:Covers full 106 45 108 45:=
  extraCheck 333630733329330196 rfl (by decide) (by unfold Allows; decide)
private theorem ufull363:Covers full 106 46 108 46:=
  empty_tile (by decide)
private theorem ufull364:Covers full 106 45 108 46:=
  byIndex 45 ufull362 ufull363
private theorem ufull365:Covers full 109 45 110 45:=
  extraCheck 339464495171340467 rfl (by decide) (by unfold Allows; decide)
private theorem ufull366:Covers full 111 45 111 45:=
  empty_tile (by decide)
private theorem ufull367:Covers full 109 45 111 45:=
  byTotal 110 ufull365 ufull366
private theorem ufull368:Covers full 109 46 111 46:=
  empty_tile (by decide)
private theorem ufull369:Covers full 109 45 111 46:=
  byIndex 45 ufull367 ufull368
private theorem ufull370:Covers full 106 45 111 46:=
  byTotal 108 ufull364 ufull369
private theorem ufull371:Covers full 106 43 111 46:=
  byIndex 44 ufull361 ufull370
private theorem ufull372:Covers full 112 43 116 44:=
  extraCheck 319781797631978207 rfl (by decide) (by unfold Allows; decide)
private theorem ufull373:Covers full 112 45 116 46:=
  empty_tile (by decide)
private theorem ufull374:Covers full 112 43 116 46:=
  byIndex 44 ufull372 ufull373
private theorem ufull375:Covers full 106 43 116 46:=
  byTotal 111 ufull371 ufull374
private theorem ufull376:Covers full 117 43 121 44:=
  extraCheck 332888440503304607 rfl (by decide) (by unfold Allows; decide)
private theorem ufull377:Covers full 122 43 126 44:=
  empty_tile (by decide)
private theorem ufull378:Covers full 117 43 126 44:=
  byTotal 121 ufull376 ufull377
private theorem ufull379:Covers full 117 45 126 46:=
  empty_tile (by decide)
private theorem ufull380:Covers full 117 43 126 46:=
  byIndex 44 ufull378 ufull379
private theorem ufull381:Covers full 106 43 126 46:=
  byTotal 116 ufull375 ufull380
private theorem ufull382:Covers full 106 47 126 50:=
  empty_tile (by decide)
private theorem ufull383:Covers full 106 43 126 50:=
  byIndex 46 ufull381 ufull382
private theorem ufull384:Covers full 85 43 126 50:=
  byTotal 105 ufull360 ufull383
private theorem ufull385:Covers full 85 35 126 50:=
  byIndex 42 ufull329 ufull384
private theorem ufull386:Covers full 127 35 147 38:=
  extraCheck 294292715901577080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull387:Covers full 127 39 132 40:=
  extraCheck 306315122584073905 rfl (by decide) (by unfold Allows; decide)
private theorem ufull388:Covers full 127 41 129 41:=
  extraCheck 304747176227335465 rfl (by decide) (by unfold Allows; decide)
private theorem ufull389:Covers full 127 42 129 42:=
  empty_tile (by decide)
private theorem ufull390:Covers full 127 41 129 42:=
  byIndex 41 ufull388 ufull389
private theorem ufull391:Covers full 130 41 132 42:=
  empty_tile (by decide)
private theorem ufull392:Covers full 127 41 132 42:=
  byTotal 129 ufull390 ufull391
private theorem ufull393:Covers full 127 39 132 42:=
  byIndex 40 ufull387 ufull392
private theorem ufull394:Covers full 133 39 137 40:=
  extraCheck 317456245386707057 rfl (by decide) (by unfold Allows; decide)
private theorem ufull395:Covers full 133 41 137 42:=
  empty_tile (by decide)
private theorem ufull396:Covers full 133 39 137 42:=
  byIndex 40 ufull394 ufull395
private theorem ufull397:Covers full 127 39 137 42:=
  byTotal 132 ufull393 ufull396
private theorem ufull398:Covers full 138 39 142 40:=
  extraCheck 328597368189340209 rfl (by decide) (by unfold Allows; decide)
private theorem ufull399:Covers full 143 39 147 40:=
  empty_tile (by decide)
private theorem ufull400:Covers full 138 39 147 40:=
  byTotal 142 ufull398 ufull399
private theorem ufull401:Covers full 138 41 147 42:=
  empty_tile (by decide)
private theorem ufull402:Covers full 138 39 147 42:=
  byIndex 40 ufull400 ufull401
private theorem ufull403:Covers full 127 39 147 42:=
  byTotal 137 ufull397 ufull402
private theorem ufull404:Covers full 127 35 147 42:=
  byIndex 38 ufull386 ufull403
private theorem ufull405:Covers full 148 35 157 38:=
  extraCheck 313649570972544543 rfl (by decide) (by unfold Allows; decide)
private theorem ufull406:Covers full 158 35 167 38:=
  extraCheck 333006426043512005 rfl (by decide) (by unfold Allows; decide)
private theorem ufull407:Covers full 148 35 167 38:=
  byTotal 157 ufull405 ufull406
private theorem ufull408:Covers full 148 39 167 42:=
  empty_tile (by decide)
private theorem ufull409:Covers full 148 35 167 42:=
  byIndex 38 ufull407 ufull408
private theorem ufull410:Covers full 127 35 167 42:=
  byTotal 147 ufull404 ufull409
private theorem ufull411:Covers full 127 43 167 50:=
  empty_tile (by decide)
private theorem ufull412:Covers full 127 35 167 50:=
  byIndex 42 ufull410 ufull411
private theorem ufull413:Covers full 85 35 167 50:=
  byTotal 126 ufull385 ufull412
private theorem ufull414:Covers full 85 51 167 66:=
  empty_tile (by decide)
private theorem ufull415:Covers full 85 35 167 66:=
  byIndex 50 ufull413 ufull414
private theorem ufull416:Covers full 1 35 167 66:=
  byTotal 84 ufull290 ufull415
private theorem ufull417:Covers full 1 3 167 66:=
  byIndex 34 ufull173 ufull416
private theorem ufull418:Covers full 168 3 209 18:=
  checked 169 153712494997749808 rfl (by decide) (by unfold Allows; decide)
private theorem ufull419:Covers full 210 3 251 18:=
  checked 191 162729793936706542 rfl (by decide) (by unfold Allows; decide)
private theorem ufull420:Covers full 168 3 251 18:=
  byTotal 209 ufull418 ufull419
private theorem ufull421:Covers full 168 19 209 26:=
  checked 204 239303838186937291 rfl (by decide) (by unfold Allows; decide)
private theorem ufull422:Covers full 168 27 188 30:=
  extraCheck 248902714914175340 rfl (by decide) (by unfold Allows; decide)
private theorem ufull423:Covers full 168 31 188 34:=
  extraCheck 308062299548220466 rfl (by decide) (by unfold Allows; decide)
private theorem ufull424:Covers full 168 27 188 34:=
  byIndex 30 ufull422 ufull423
private theorem ufull425:Covers full 189 27 209 30:=
  extraCheck 276127135141876888 rfl (by decide) (by unfold Allows; decide)
private theorem ufull426:Covers full 189 31 209 34:=
  empty_tile (by decide)
private theorem ufull427:Covers full 189 27 209 34:=
  byIndex 30 ufull425 ufull426
private theorem ufull428:Covers full 168 27 209 34:=
  byTotal 188 ufull424 ufull427
private theorem ufull429:Covers full 168 19 209 34:=
  byIndex 26 ufull421 ufull428
private theorem ufull430:Covers full 210 19 251 26:=
  extraCheck 222486882820596663 rfl (by decide) (by unfold Allows; decide)
private theorem ufull431:Covers full 210 27 251 34:=
  empty_tile (by decide)
private theorem ufull432:Covers full 210 19 251 34:=
  byIndex 26 ufull430 ufull431
private theorem ufull433:Covers full 168 19 251 34:=
  byTotal 209 ufull429 ufull432
private theorem ufull434:Covers full 168 3 251 34:=
  byIndex 18 ufull420 ufull433
private theorem ufull435:Covers full 252 3 334 18:=
  checked 206 200128946919259547 rfl (by decide) (by unfold Allows; decide)
private theorem ufull436:Covers full 252 19 334 34:=
  empty_tile (by decide)
private theorem ufull437:Covers full 252 3 334 34:=
  byIndex 18 ufull435 ufull436
private theorem ufull438:Covers full 168 3 334 34:=
  byTotal 251 ufull434 ufull437
private theorem ufull439:Covers full 168 35 334 66:=
  empty_tile (by decide)
private theorem ufull440:Covers full 168 3 334 66:=
  byIndex 34 ufull438 ufull439
private theorem ufull441:Covers full 1 3 334 66:=
  byTotal 167 ufull417 ufull440
private theorem lfull1:LowCovers full 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem lfull2:LowCovers full 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem lfull3:LowCovers full 1 2 167 34:=
  lowTotal 84 lfull1 lfull2
private theorem lfull4:LowCovers full 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem lfull5:LowCovers full 1 2 167 66:=
  lowIndex 34 lfull3 lfull4
private theorem lfull6:LowCovers full 168 2 334 66:=
  checkedLow 152417785275975879 rfl (by unfold Allows; decide)
private theorem lfull7:LowCovers full 1 2 334 66:=
  lowTotal 167 lfull5 lfull6
theorem full_cert:Certified full ∧ LowCertified full:=
  ⟨ufull441,lfull7⟩

private theorem udivided1:Covers divided 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem udivided2:Covers divided 12 3 21 4:=
  checked 14 6267397036000472 rfl (by decide) (by unfold Allows; decide)
private theorem udivided3:Covers divided 12 5 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided4:Covers divided 12 3 21 6:=
  byIndex 4 udivided2 udivided3
private theorem udivided5:Covers divided 1 3 21 6:=
  byTotal 11 udivided1 udivided4
private theorem udivided6:Covers divided 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem udivided7:Covers divided 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem udivided8:Covers divided 12 9 21 10:=
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
private theorem udivided9:Covers divided 12 7 21 10:=
  byIndex 8 udivided7 udivided8
private theorem udivided10:Covers divided 1 7 21 10:=
  byTotal 11 udivided6 udivided9
private theorem udivided11:Covers divided 1 3 21 10:=
  byIndex 6 udivided5 udivided10
private theorem udivided12:Covers divided 22 3 27 4:=
  checked 14 8080134731563963 rfl (by decide) (by unfold Allows; decide)
private theorem udivided13:Covers divided 22 5 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem udivided14:Covers divided 22 3 27 6:=
  byIndex 4 udivided12 udivided13
private theorem udivided15:Covers divided 28 3 32 4:=
  checked 14 9590749477866872 rfl (by decide) (by unfold Allows; decide)
private theorem udivided16:Covers divided 28 5 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided17:Covers divided 28 3 32 6:=
  byIndex 4 udivided15 udivided16
private theorem udivided18:Covers divided 22 3 32 6:=
  byTotal 27 udivided14 udivided17
private theorem udivided19:Covers divided 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided20:Covers divided 33 5 37 6:=
  checked 14 45422729954832087 rfl (by decide) (by unfold Allows; decide)
private theorem udivided21:Covers divided 38 5 40 5:=
  checked 14 14003789127825469 rfl (by decide) (by unfold Allows; decide)
private theorem udivided22:Covers divided 38 6 40 6:=
  checked 14 49086783420891360 rfl (by decide) (by unfold Allows; decide)
private theorem udivided23:Covers divided 38 5 40 6:=
  byIndex 5 udivided21 udivided22
private theorem udivided24:Covers divided 41 5 42 5:=
  checked 14 14710171920459229 rfl (by decide) (by unfold Allows; decide)
private theorem udivided25:Covers divided 41 6 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem udivided26:Covers divided 41 5 42 6:=
  byIndex 5 udivided24 udivided25
private theorem udivided27:Covers divided 38 5 42 6:=
  byTotal 40 udivided23 udivided26
private theorem udivided28:Covers divided 33 5 42 6:=
  byTotal 37 udivided20 udivided27
private theorem udivided29:Covers divided 33 3 42 6:=
  byIndex 4 udivided19 udivided28
private theorem udivided30:Covers divided 22 3 42 6:=
  byTotal 32 udivided18 udivided29
private theorem udivided31:Covers divided 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem udivided32:Covers divided 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem udivided33:Covers divided 25 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided34:Covers divided 25 10 27 10:=
  checked 15 74740380993871260 rfl (by decide) (by unfold Allows; decide)
private theorem udivided35:Covers divided 25 9 27 10:=
  byIndex 9 udivided33 udivided34
private theorem udivided36:Covers divided 22 9 27 10:=
  byTotal 24 udivided32 udivided35
private theorem udivided37:Covers divided 22 7 27 10:=
  byIndex 8 udivided31 udivided36
private theorem udivided38:Covers divided 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem udivided39:Covers divided 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided40:Covers divided 29 9 29 9:=
  checked 15 74708220371489840 rfl (by decide) (by unfold Allows; decide)
private theorem udivided41:Covers divided 28 9 29 9:=
  byTotal 28 udivided39 udivided40
private theorem udivided42:Covers divided 30 9 30 9:=
  ninthCheck 44607240688158720 71286284185749581 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)
private theorem udivided43:Covers divided 28 9 30 9:=
  byTotal 29 udivided41 udivided42
private theorem udivided44:Covers divided 28 10 30 10:=
  byTotal 29 (checked 15 80144909377802540 rfl (by decide) (by unfold Allows; decide)) (checked 20 58480357813954009 rfl (by decide) (by unfold Allows; decide))
private theorem udivided45:Covers divided 28 9 30 10:=
  byIndex 9 udivided43 udivided44
private theorem udivided46:Covers divided 31 9 32 10:=
  byIndex 9 (byTotal 31 (ninthCheck 46091307460120780 73611134182431618 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)) (dualCheck 17 70511985309176965 Duo.p2 rfl (by decide) (by unfold Allows; decide))) (checked 23 52951021172219676 rfl (by decide) (by unfold Allows; decide))
private theorem udivided47:Covers divided 28 9 32 10:=
  byTotal 30 udivided45 udivided46
private theorem udivided48:Covers divided 28 7 32 10:=
  byIndex 8 udivided38 udivided47
private theorem udivided49:Covers divided 22 7 32 10:=
  byTotal 27 udivided37 udivided48
private theorem udivided50:Covers divided 33 7 37 8:=
  checked 14 55137788597229949 rfl (by decide) (by unfold Allows; decide)
private theorem udivided51:Covers divided 38 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem udivided52:Covers divided 33 7 42 8:=
  byTotal 37 udivided50 udivided51
private theorem udivided53:Covers divided 33 9 42 10:=
  byTotal 37 (byTotal 35 (byIndex 9 (byTotal 34 (dualCheck 17 74829563874443605 Duo.p2 rfl (by decide) (by unfold Allows; decide)) (checked 20 63402173188180997 rfl (by decide) (by unfold Allows; decide))) (checked 29 44473151321352175 rfl (by decide) (by unfold Allows; decide))) (checked 23 61057813748116596 rfl (by decide) (by unfold Allows; decide))) (checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide))
private theorem udivided54:Covers divided 33 7 42 10:=
  byIndex 8 udivided52 udivided53
private theorem udivided55:Covers divided 22 7 42 10:=
  byTotal 32 udivided49 udivided54
private theorem udivided56:Covers divided 22 3 42 10:=
  byIndex 6 udivided30 udivided55
private theorem udivided57:Covers divided 1 3 42 10:=
  byTotal 21 udivided11 udivided56
private theorem udivided58:Covers divided 1 11 6 14:=
  checked 14 74135877027164116 rfl (by decide) (by unfold Allows; decide)
private theorem udivided59:Covers divided 7 11 11 14:=
  checked 14 82277562336204916 rfl (by decide) (by unfold Allows; decide)
private theorem udivided60:Covers divided 1 11 11 14:=
  byTotal 6 udivided58 udivided59
private theorem udivided61:Covers divided 12 11 16 12:=
  checked 14 83702795482828450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided62:Covers divided 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided63:Covers divided 17 12 19 12:=
  checked 15 90159188691265480 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 17 11 19 12:=
  byIndex 11 udivided62 udivided63
private theorem udivided65:Covers divided 20 11 21 11:=
  checked 14 68175350491537440 rfl (by decide) (by unfold Allows; decide)
private theorem udivided66:Covers divided 20 12 21 12:=
  checked 20 69962545506935350 rfl (by decide) (by unfold Allows; decide)
private theorem udivided67:Covers divided 20 11 21 12:=
  byIndex 11 udivided65 udivided66
private theorem udivided68:Covers divided 17 11 21 12:=
  byTotal 19 udivided64 udivided67
private theorem udivided69:Covers divided 12 11 21 12:=
  byTotal 16 udivided61 udivided68
private theorem udivided70:Covers divided 12 13 21 14:=
  byTotal 16 (checked 15 85298547149387640 rfl (by decide) (by unfold Allows; decide)) (checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide))
private theorem udivided71:Covers divided 12 11 21 14:=
  byIndex 12 udivided69 udivided70
private theorem udivided72:Covers divided 1 11 21 14:=
  byTotal 11 udivided60 udivided71
private theorem udivided73:Covers divided 1 15 6 16:=
  byTotal 3 (empty_tile (by decide)) (checked 17 100277350702003217 rfl (by decide) (by unfold Allows; decide))
private theorem udivided74:Covers divided 1 17 6 18:=
  checked 38 63197459587630779 rfl (by decide) (by unfold Allows; decide)
private theorem udivided75:Covers divided 1 15 6 18:=
  byIndex 16 udivided73 udivided74
private theorem udivided76:Covers divided 7 15 11 18:=
  checked 26 104930036577183673 rfl (by decide) (by unfold Allows; decide)
private theorem udivided77:Covers divided 1 15 11 18:=
  byTotal 6 udivided75 udivided76
private theorem udivided78:Covers divided 12 15 21 18:=
  checked 41 74114482965566286 rfl (by decide) (by unfold Allows; decide)
private theorem udivided79:Covers divided 1 15 21 18:=
  byTotal 11 udivided77 udivided78
private theorem udivided80:Covers divided 1 11 21 18:=
  byIndex 14 udivided72 udivided79
private theorem udivided81:Covers divided 22 11 27 12:=
  byTotal 24 (byIndex 11 (checked 14 77620247941621680 rfl (by decide) (by unfold Allows; decide)) (checked 26 58719251634868424 rfl (by decide) (by unfold Allows; decide))) (byIndex 11 (checked 20 56336270547574418 rfl (by decide) (by unfold Allows; decide)) (checked 35 47241321924563955 rfl (by decide) (by unfold Allows; decide)))
private theorem udivided82:Covers divided 22 13 27 14:=
  checked 41 44196838497959810 rfl (by decide) (by unfold Allows; decide)
private theorem udivided83:Covers divided 22 11 27 14:=
  byIndex 12 udivided81 udivided82
private theorem udivided84:Covers divided 28 11 32 14:=
  checked 29 76062115306980092 rfl (by decide) (by unfold Allows; decide)
private theorem udivided85:Covers divided 22 11 32 14:=
  byTotal 27 udivided83 udivided84
private theorem udivided86:Covers divided 33 11 42 14:=
  checked 44 62777689465841502 rfl (by decide) (by unfold Allows; decide)
private theorem udivided87:Covers divided 22 11 42 14:=
  byTotal 32 udivided85 udivided86
private theorem udivided88:Covers divided 22 15 42 18:=
  checked 66 84594365462998194 rfl (by decide) (by unfold Allows; decide)
private theorem udivided89:Covers divided 22 11 42 18:=
  byIndex 14 udivided87 udivided88
private theorem udivided90:Covers divided 1 11 42 18:=
  byTotal 21 udivided80 udivided89
private theorem udivided91:Covers divided 1 3 42 18:=
  byIndex 10 udivided57 udivided90
private theorem udivided92:Covers divided 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem udivided93:Covers divided 43 5 45 5:=
  checked 14 15769746109409869 rfl (by decide) (by unfold Allows; decide)
private theorem udivided94:Covers divided 43 6 45 6:=
  checked 14 55193539197656814 rfl (by decide) (by unfold Allows; decide)
private theorem udivided95:Covers divided 43 5 45 6:=
  byIndex 5 udivided93 udivided94
private theorem udivided96:Covers divided 46 5 48 5:=
  checked 14 16829320298360509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided97:Covers divided 46 6 48 6:=
  byTotal 47 (checked 14 57636241508362996 rfl (by decide) (by unfold Allows; decide)) (dualCheck 15 53952793275073080 Duo.p4 rfl (by decide) (by unfold Allows; decide))
private theorem udivided98:Covers divided 46 5 48 6:=
  byIndex 5 udivided96 udivided97
private theorem udivided99:Covers divided 43 5 48 6:=
  byTotal 45 udivided95 udivided98
private theorem udivided100:Covers divided 43 3 48 6:=
  byIndex 4 udivided92 udivided99
private theorem udivided101:Covers divided 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem udivided102:Covers divided 49 5 51 5:=
  checked 14 17888894487311149 rfl (by decide) (by unfold Allows; decide)
private theorem udivided103:Covers divided 49 6 51 6:=
  checked 17 49124150530537782 rfl (by decide) (by unfold Allows; decide)
private theorem udivided104:Covers divided 49 5 51 6:=
  byIndex 5 udivided102 udivided103
private theorem udivided105:Covers divided 52 5 53 6:=
  byIndex 5 (checked 14 18595277279944909 rfl (by decide) (by unfold Allows; decide)) (checked 26 31069905775882476 rfl (by decide) (by unfold Allows; decide))
private theorem udivided106:Covers divided 49 5 53 6:=
  byTotal 51 udivided104 udivided105
private theorem udivided107:Covers divided 49 3 53 6:=
  byIndex 4 udivided101 udivided106
private theorem udivided108:Covers divided 43 3 53 6:=
  byTotal 48 udivided100 udivided107
private theorem udivided109:Covers divided 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem udivided110:Covers divided 54 5 63 6:=
  byTotal 58 (byTotal 56 (byIndex 5 (checked 17 15443097582703645 rfl (by decide) (by unfold Allows; decide)) (checked 33 25163747365731632 rfl (by decide) (by unfold Allows; decide))) (checked 26 33990528103900737 rfl (by decide) (by unfold Allows; decide))) (checked 33 28298548664471232 rfl (by decide) (by unfold Allows; decide))
private theorem udivided111:Covers divided 54 3 63 6:=
  byIndex 4 udivided109 udivided110
private theorem udivided112:Covers divided 43 3 63 6:=
  byTotal 53 udivided108 udivided111
private theorem udivided113:Covers divided 43 7 48 8:=
  byTotal 45 (byIndex 7 (checked 14 61111417259379556 rfl (by decide) (by unfold Allows; decide)) (checked 29 28358548020466356 rfl (by decide) (by unfold Allows; decide))) (checked 23 39318735688404936 rfl (by decide) (by unfold Allows; decide))
private theorem udivided114:Covers divided 43 9 48 10:=
  checked 44 38484271909799912 rfl (by decide) (by unfold Allows; decide)
private theorem udivided115:Covers divided 43 7 48 10:=
  byIndex 8 udivided113 udivided114
private theorem udivided116:Covers divided 49 7 53 10:=
  checked 33 57999699993991160 rfl (by decide) (by unfold Allows; decide)
private theorem udivided117:Covers divided 43 7 53 10:=
  byTotal 48 udivided115 udivided116
private theorem udivided118:Covers divided 54 7 63 10:=
  checked 47 46915061428536627 rfl (by decide) (by unfold Allows; decide)
private theorem udivided119:Covers divided 43 7 63 10:=
  byTotal 53 udivided117 udivided118
private theorem udivided120:Covers divided 43 3 63 10:=
  byIndex 6 udivided112 udivided119
private theorem udivided121:Covers divided 64 3 74 6:=
  byTotal 69 (byIndex 4 (checked 17 16318734614685171 rfl (by decide) (by unfold Allows; decide)) (checked 47 21126491731532749 rfl (by decide) (by unfold Allows; decide))) (checked 35 31148123429120655 rfl (by decide) (by unfold Allows; decide))
private theorem udivided122:Covers divided 75 3 84 6:=
  checked 49 24588882104797846 rfl (by decide) (by unfold Allows; decide)
private theorem udivided123:Covers divided 64 3 84 6:=
  byTotal 74 udivided121 udivided122
private theorem udivided124:Covers divided 64 7 84 10:=
  checked 71 40371077635749307 rfl (by decide) (by unfold Allows; decide)
private theorem udivided125:Covers divided 64 3 84 10:=
  byIndex 6 udivided123 udivided124
private theorem udivided126:Covers divided 43 3 84 10:=
  byTotal 63 udivided120 udivided125
private theorem udivided127:Covers divided 43 11 63 14:=
  checked 69 57970497505262756 rfl (by decide) (by unfold Allows; decide)
private theorem udivided128:Covers divided 43 15 63 18:=
  checked 105 77136358523588894 rfl (by decide) (by unfold Allows; decide)
private theorem udivided129:Covers divided 43 11 63 18:=
  byIndex 14 udivided127 udivided128
private theorem udivided130:Covers divided 64 11 84 18:=
  checked 107 100061270333108155 rfl (by decide) (by unfold Allows; decide)
private theorem udivided131:Covers divided 43 11 84 18:=
  byTotal 63 udivided129 udivided130
private theorem udivided132:Covers divided 43 3 84 18:=
  byIndex 10 udivided126 udivided131
private theorem udivided133:Covers divided 1 3 84 18:=
  byTotal 42 udivided91 udivided132
private theorem udivided134:Covers divided 1 19 21 26:=
  checked 64 105721649322340705 rfl (by decide) (by unfold Allows; decide)
private theorem udivided135:Covers divided 22 19 42 26:=
  checked 104 101294152700561341 rfl (by decide) (by unfold Allows; decide)
private theorem udivided136:Covers divided 1 19 42 26:=
  byTotal 21 udivided134 udivided135
private theorem udivided137:Covers divided 1 27 42 34:=
  checked 129 153001807729549441 rfl (by decide) (by unfold Allows; decide)
private theorem udivided138:Covers divided 1 19 42 34:=
  byIndex 26 udivided136 udivided137
private theorem udivided139:Covers divided 43 19 84 26:=
  byTotal 63 (checked 131 117130664142474731 rfl (by decide) (by unfold Allows; decide)) (checked 152 132582151662529098 rfl (by decide) (by unfold Allows; decide))
private theorem udivided140:Covers divided 43 27 63 34:=
  checked 166 171666918185695219 rfl (by decide) (by unfold Allows; decide)
private theorem udivided141:Covers divided 64 27 84 34:=
  checked 178 209629643169219495 rfl (by decide) (by unfold Allows; decide)
private theorem udivided142:Covers divided 43 27 84 34:=
  byTotal 63 udivided140 udivided141
private theorem udivided143:Covers divided 43 19 84 34:=
  byIndex 26 udivided139 udivided142
private theorem udivided144:Covers divided 1 19 84 34:=
  byTotal 42 udivided138 udivided143
private theorem udivided145:Covers divided 1 3 84 34:=
  byIndex 18 udivided133 udivided144
private theorem udivided146:Covers divided 85 3 105 10:=
  byIndex 6 (checked 73 20188867052960928 rfl (by decide) (by unfold Allows; decide)) (checked 108 32630512910536134 rfl (by decide) (by unfold Allows; decide))
private theorem udivided147:Covers divided 106 3 126 10:=
  checked 110 38384807775529303 rfl (by decide) (by unfold Allows; decide)
private theorem udivided148:Covers divided 85 3 126 10:=
  byTotal 105 udivided146 udivided147
private theorem udivided149:Covers divided 85 11 105 18:=
  checked 133 99575658922157147 rfl (by decide) (by unfold Allows; decide)
private theorem udivided150:Covers divided 106 11 126 18:=
  checked 153 103221994700784067 rfl (by decide) (by unfold Allows; decide)
private theorem udivided151:Covers divided 85 11 126 18:=
  byTotal 105 udivided149 udivided150
private theorem udivided152:Covers divided 85 3 126 18:=
  byIndex 10 udivided148 udivided151
private theorem udivided153:Covers divided 127 3 167 10:=
  checked 136 40877356499464137 rfl (by decide) (by unfold Allows; decide)
private theorem udivided154:Covers divided 127 11 167 18:=
  byTotal 147 (checked 168 109222804547604794 rfl (by decide) (by unfold Allows; decide)) (checked 180 115476537170350882 rfl (by decide) (by unfold Allows; decide))
private theorem udivided155:Covers divided 127 3 167 18:=
  byIndex 10 udivided153 udivided154
private theorem udivided156:Covers divided 85 3 167 18:=
  byTotal 126 udivided152 udivided155
private theorem udivided157:Covers divided 85 19 105 26:=
  checked 167 149492415763395766 rfl (by decide) (by unfold Allows; decide)
private theorem udivided158:Covers divided 106 19 126 26:=
  checked 179 166356657799300999 rfl (by decide) (by unfold Allows; decide)
private theorem udivided159:Covers divided 85 19 126 26:=
  byTotal 105 udivided157 udivided158
private theorem udivided160:Covers divided 85 27 105 30:=
  checked 189 196758449765309651 rfl (by decide) (by unfold Allows; decide)
private theorem udivided161:Covers divided 85 31 105 34:=
  checked 197 233962203324528364 rfl (by decide) (by unfold Allows; decide)
private theorem udivided162:Covers divided 85 27 105 34:=
  byIndex 30 udivided160 udivided161
private theorem udivided163:Covers divided 106 27 126 30:=
  checked 197 224990703584135547 rfl (by decide) (by unfold Allows; decide)
private theorem udivided164:Covers divided 106 31 116 34:=
  checked 204 248495687073661350 rfl (by decide) (by unfold Allows; decide)
private theorem udivided165:Covers divided 117 31 126 34:=
  byIndex 32 (checked 207 223568273283014727 rfl (by decide) (by unfold Allows; decide)) (checked 210 261314721426587409 rfl (by decide) (by unfold Allows; decide))
private theorem udivided166:Covers divided 106 31 126 34:=
  byTotal 116 udivided164 udivided165
private theorem udivided167:Covers divided 106 27 126 34:=
  byIndex 30 udivided163 udivided166
private theorem udivided168:Covers divided 85 27 126 34:=
  byTotal 105 udivided162 udivided167
private theorem udivided169:Covers divided 85 19 126 34:=
  byIndex 26 udivided159 udivided168
private theorem udivided170:Covers divided 127 19 147 26:=
  byIndex 22 (checked 189 136504438043562419 rfl (by decide) (by unfold Allows; decide)) (checked 197 175467976083283741 rfl (by decide) (by unfold Allows; decide))
private theorem udivided171:Covers divided 148 19 167 22:=
  checked 198 147611121126127009 rfl (by decide) (by unfold Allows; decide)
private theorem udivided172:Covers divided 148 23 167 26:=
  checked 204 191920598510518684 rfl (by decide) (by unfold Allows; decide)
private theorem udivided173:Covers divided 148 19 167 26:=
  byIndex 22 udivided171 udivided172
private theorem udivided174:Covers divided 127 19 167 26:=
  byTotal 147 udivided170 udivided173
private theorem udivided175:Covers divided 127 27 137 30:=
  checked 204 235530561390781788 rfl (by decide) (by unfold Allows; decide)
private theorem udivided176:Covers divided 138 27 147 28:=
  checked 207 205655745458263478 rfl (by decide) (by unfold Allows; decide)
private theorem udivided177:Covers divided 138 29 147 30:=
  checked 210 244924257653608681 rfl (by decide) (by unfold Allows; decide)
private theorem udivided178:Covers divided 138 27 147 30:=
  byIndex 28 udivided176 udivided177
private theorem udivided179:Covers divided 127 27 147 30:=
  byTotal 137 udivided175 udivided178
private theorem udivided180:Covers divided 127 31 132 34:=
  byIndex 32 (checked 210 230491111692462096 rfl (by decide) (by unfold Allows; decide)) (checked 212 270712229068910006 rfl (by decide) (by unfold Allows; decide))
private theorem udivided181:Covers divided 133 31 137 32:=
  checked 211 237811396294119528 rfl (by decide) (by unfold Allows; decide)
private theorem udivided182:Covers divided 133 33 137 34:=
  checked 214 277967360152374514 rfl (by decide) (by unfold Allows; decide)
private theorem udivided183:Covers divided 133 31 137 34:=
  byIndex 32 udivided181 udivided182
private theorem udivided184:Covers divided 127 31 137 34:=
  byTotal 132 udivided180 udivided183
private theorem udivided185:Covers divided 138 31 147 32:=
  checked 213 252242814508815609 rfl (by decide) (by unfold Allows; decide)
private theorem udivided186:Covers divided 138 33 147 34:=
  extraCheck 242454159172388744 rfl (by decide) (by unfold Allows; decide)
private theorem udivided187:Covers divided 138 31 147 34:=
  byIndex 32 udivided185 udivided186
private theorem udivided188:Covers divided 127 31 147 34:=
  byTotal 137 udivided184 udivided187
private theorem udivided189:Covers divided 127 27 147 34:=
  byIndex 30 udivided179 udivided188
private theorem udivided190:Covers divided 148 27 157 28:=
  checked 210 216136761482982837 rfl (by decide) (by unfold Allows; decide)
private theorem udivided191:Covers divided 148 29 157 30:=
  checked 213 257414284900223117 rfl (by decide) (by unfold Allows; decide)
private theorem udivided192:Covers divided 148 27 157 30:=
  byIndex 28 udivided190 udivided191
private theorem udivided193:Covers divided 158 27 167 28:=
  checked 213 226318319906995928 rfl (by decide) (by unfold Allows; decide)
private theorem udivided194:Covers divided 158 29 167 30:=
  extraCheck 221678294686473792 rfl (by decide) (by unfold Allows; decide)
private theorem udivided195:Covers divided 158 27 167 30:=
  byIndex 28 udivided193 udivided194
private theorem udivided196:Covers divided 148 27 167 30:=
  byTotal 157 udivided192 udivided195
private theorem udivided197:Covers divided 148 31 157 34:=
  extraCheck 258456144629908676 rfl (by decide) (by unfold Allows; decide)
private theorem udivided198:Covers divided 158 31 167 34:=
  extraCheck 274458130087428608 rfl (by decide) (by unfold Allows; decide)
private theorem udivided199:Covers divided 148 31 167 34:=
  byTotal 157 udivided197 udivided198
private theorem udivided200:Covers divided 148 27 167 34:=
  byIndex 30 udivided196 udivided199
private theorem udivided201:Covers divided 127 27 167 34:=
  byTotal 147 udivided189 udivided200
private theorem udivided202:Covers divided 127 19 167 34:=
  byIndex 26 udivided174 udivided201
private theorem udivided203:Covers divided 85 19 167 34:=
  byTotal 126 udivided169 udivided202
private theorem udivided204:Covers divided 85 3 167 34:=
  byIndex 18 udivided156 udivided203
private theorem udivided205:Covers divided 1 3 167 34:=
  byTotal 84 udivided145 udivided204
private theorem udivided206:Covers divided 1 35 42 42:=
  checked 164 204866840966615144 rfl (by decide) (by unfold Allows; decide)
private theorem udivided207:Covers divided 1 43 42 50:=
  checked 187 265248490425794350 rfl (by decide) (by unfold Allows; decide)
private theorem udivided208:Covers divided 1 35 42 50:=
  byIndex 42 udivided206 udivided207
private theorem udivided209:Covers divided 43 35 63 42:=
  checked 188 245106608440799979 rfl (by decide) (by unfold Allows; decide)
private theorem udivided210:Covers divided 64 35 84 38:=
  checked 196 231280999995911166 rfl (by decide) (by unfold Allows; decide)
private theorem udivided211:Covers divided 64 39 84 42:=
  checked 203 295824192798235600 rfl (by decide) (by unfold Allows; decide)
private theorem udivided212:Covers divided 64 35 84 42:=
  byIndex 38 udivided210 udivided211
private theorem udivided213:Covers divided 43 35 84 42:=
  byTotal 63 udivided209 udivided212
private theorem udivided214:Covers divided 43 43 63 50:=
  checked 203 308950111288047415 rfl (by decide) (by unfold Allows; decide)
private theorem udivided215:Covers divided 64 43 84 46:=
  byTotal 74 (checked 209 299303827218985883 rfl (by decide) (by unfold Allows; decide)) (checked 212 331688459786611104 rfl (by decide) (by unfold Allows; decide))
private theorem udivided216:Covers divided 64 47 74 50:=
  checked 214 338896001100193358 rfl (by decide) (by unfold Allows; decide)
private theorem udivided217:Covers divided 75 47 84 50:=
  extraCheck 310195843558744099 rfl (by decide) (by unfold Allows; decide)
private theorem udivided218:Covers divided 64 47 84 50:=
  byTotal 74 udivided216 udivided217
private theorem udivided219:Covers divided 64 43 84 50:=
  byIndex 46 udivided215 udivided218
private theorem udivided220:Covers divided 43 43 84 50:=
  byTotal 63 udivided214 udivided219
private theorem udivided221:Covers divided 43 35 84 50:=
  byIndex 42 udivided213 udivided220
private theorem udivided222:Covers divided 1 35 84 50:=
  byTotal 42 udivided208 udivided221
private theorem udivided223:Covers divided 1 51 42 58:=
  byTotal 21 (checked 202 343253361578409174 rfl (by decide) (by unfold Allows; decide)) (checked 208 374596357071571985 rfl (by decide) (by unfold Allows; decide))
private theorem udivided224:Covers divided 1 59 21 62:=
  checked 213 381671452092173700 rfl (by decide) (by unfold Allows; decide)
private theorem udivided225:Covers divided 1 63 21 66:=
  extraCheck 394896198308000134 rfl (by decide) (by unfold Allows; decide)
private theorem udivided226:Covers divided 1 59 21 66:=
  byIndex 62 udivided224 udivided225
private theorem udivided227:Covers divided 22 59 42 66:=
  extraCheck 438818041828105128 rfl (by decide) (by unfold Allows; decide)
private theorem udivided228:Covers divided 1 59 42 66:=
  byTotal 21 udivided226 udivided227
private theorem udivided229:Covers divided 1 51 42 66:=
  byIndex 58 udivided223 udivided228
private theorem udivided230:Covers divided 43 51 63 54:=
  checked 214 365083583855416856 rfl (by decide) (by unfold Allows; decide)
private theorem udivided231:Covers divided 43 55 63 58:=
  extraCheck 337739240946881356 rfl (by decide) (by unfold Allows; decide)
private theorem udivided232:Covers divided 43 51 63 58:=
  byIndex 54 udivided230 udivided231
private theorem udivided233:Covers divided 64 51 84 54:=
  extraCheck 385629626317001570 rfl (by decide) (by unfold Allows; decide)
private theorem udivided234:Covers divided 64 55 84 58:=
  empty_tile (by decide)
private theorem udivided235:Covers divided 64 51 84 58:=
  byIndex 54 udivided233 udivided234
private theorem udivided236:Covers divided 43 51 84 58:=
  byTotal 63 udivided232 udivided235
private theorem udivided237:Covers divided 43 59 84 66:=
  empty_tile (by decide)
private theorem udivided238:Covers divided 43 51 84 66:=
  byIndex 58 udivided236 udivided237
private theorem udivided239:Covers divided 1 51 84 66:=
  byTotal 42 udivided229 udivided238
private theorem udivided240:Covers divided 1 35 84 66:=
  byIndex 50 udivided222 udivided239
private theorem udivided241:Covers divided 85 35 105 38:=
  checked 203 275827132361550290 rfl (by decide) (by unfold Allows; decide)
private theorem udivided242:Covers divided 85 39 95 42:=
  byTotal 90 (checked 209 306375937526857204 rfl (by decide) (by unfold Allows; decide)) (byIndex 40 (checked 211 278762215316098279 rfl (by decide) (by unfold Allows; decide)) (checked 213 316209271140970496 rfl (by decide) (by unfold Allows; decide)))
private theorem udivided243:Covers divided 96 39 105 40:=
  checked 212 305041351184269928 rfl (by decide) (by unfold Allows; decide)
private theorem udivided244:Covers divided 96 41 105 42:=
  extraCheck 281795191342649591 rfl (by decide) (by unfold Allows; decide)
private theorem udivided245:Covers divided 96 39 105 42:=
  byIndex 40 udivided243 udivided244
private theorem udivided246:Covers divided 85 39 105 42:=
  byTotal 95 udivided242 udivided245
private theorem udivided247:Covers divided 85 35 105 42:=
  byIndex 38 udivided241 udivided246
private theorem udivided248:Covers divided 106 35 116 38:=
  byTotal 111 (checked 209 282395542477370882 rfl (by decide) (by unfold Allows; decide)) (byIndex 36 (checked 211 281149805792371227 rfl (by decide) (by unfold Allows; decide)) (checked 214 287583860104401365 rfl (by decide) (by unfold Allows; decide)))
private theorem udivided249:Covers divided 117 35 121 36:=
  checked 212 291371667265412456 rfl (by decide) (by unfold Allows; decide)
private theorem udivided250:Covers divided 122 35 126 36:=
  byTotal 124 (byIndex 35 (checked 214 257493614170381557 rfl (by decide) (by unfold Allows; decide)) (checked 215 294090517786160359 rfl (by decide) (by unfold Allows; decide))) (extraCheck 244456360278491086 rfl (by decide) (by unfold Allows; decide))
private theorem udivided251:Covers divided 117 35 126 36:=
  byTotal 121 udivided249 udivided250
private theorem udivided252:Covers divided 117 37 126 38:=
  extraCheck 253643320252545409 rfl (by decide) (by unfold Allows; decide)
private theorem udivided253:Covers divided 117 35 126 38:=
  byIndex 36 udivided251 udivided252
private theorem udivided254:Covers divided 106 35 126 38:=
  byTotal 116 udivided248 udivided253
private theorem udivided255:Covers divided 106 39 116 42:=
  extraCheck 309745416747887753 rfl (by decide) (by unfold Allows; decide)
private theorem udivided256:Covers divided 117 39 126 40:=
  extraCheck 292945775220914122 rfl (by decide) (by unfold Allows; decide)
private theorem udivided257:Covers divided 117 41 126 42:=
  extraCheck 335154712570831537 rfl (by decide) (by unfold Allows; decide)
private theorem udivided258:Covers divided 117 39 126 42:=
  byIndex 40 udivided256 udivided257
private theorem udivided259:Covers divided 106 39 126 42:=
  byTotal 116 udivided255 udivided258
private theorem udivided260:Covers divided 106 35 126 42:=
  byIndex 38 udivided254 udivided259
private theorem udivided261:Covers divided 85 35 126 42:=
  byTotal 105 udivided247 udivided260
private theorem udivided262:Covers divided 85 43 105 46:=
  extraCheck 329815125254100545 rfl (by decide) (by unfold Allows; decide)
private theorem udivided263:Covers divided 85 47 95 50:=
  extraCheck 347713349251915201 rfl (by decide) (by unfold Allows; decide)
private theorem udivided264:Covers divided 96 47 105 48:=
  extraCheck 371223780631733928 rfl (by decide) (by unfold Allows; decide)
private theorem udivided265:Covers divided 96 49 105 50:=
  empty_tile (by decide)
private theorem udivided266:Covers divided 96 47 105 50:=
  byIndex 48 udivided264 udivided265
private theorem udivided267:Covers divided 85 47 105 50:=
  byTotal 95 udivided263 udivided266
private theorem udivided268:Covers divided 85 43 105 50:=
  byIndex 46 udivided262 udivided267
private theorem udivided269:Covers divided 106 43 111 46:=
  extraCheck 347574892871762234 rfl (by decide) (by unfold Allows; decide)
private theorem udivided270:Covers divided 112 43 116 44:=
  extraCheck 319781797631978207 rfl (by decide) (by unfold Allows; decide)
private theorem udivided271:Covers divided 112 45 116 46:=
  empty_tile (by decide)
private theorem udivided272:Covers divided 112 43 116 46:=
  byIndex 44 udivided270 udivided271
private theorem udivided273:Covers divided 106 43 116 46:=
  byTotal 111 udivided269 udivided272
private theorem udivided274:Covers divided 117 43 126 44:=
  extraCheck 345995083374631007 rfl (by decide) (by unfold Allows; decide)
private theorem udivided275:Covers divided 117 45 126 46:=
  empty_tile (by decide)
private theorem udivided276:Covers divided 117 43 126 46:=
  byIndex 44 udivided274 udivided275
private theorem udivided277:Covers divided 106 43 126 46:=
  byTotal 116 udivided273 udivided276
private theorem udivided278:Covers divided 106 47 126 50:=
  empty_tile (by decide)
private theorem udivided279:Covers divided 106 43 126 50:=
  byIndex 46 udivided277 udivided278
private theorem udivided280:Covers divided 85 43 126 50:=
  byTotal 105 udivided268 udivided279
private theorem udivided281:Covers divided 85 35 126 50:=
  byIndex 42 udivided261 udivided280
private theorem udivided282:Covers divided 127 35 147 38:=
  extraCheck 294292715901577080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided283:Covers divided 127 39 132 40:=
  extraCheck 306315122584073905 rfl (by decide) (by unfold Allows; decide)
private theorem udivided284:Covers divided 127 41 129 41:=
  extraCheck 304747176227335465 rfl (by decide) (by unfold Allows; decide)
private theorem udivided285:Covers divided 127 42 129 42:=
  empty_tile (by decide)
private theorem udivided286:Covers divided 127 41 129 42:=
  byIndex 41 udivided284 udivided285
private theorem udivided287:Covers divided 130 41 132 42:=
  empty_tile (by decide)
private theorem udivided288:Covers divided 127 41 132 42:=
  byTotal 129 udivided286 udivided287
private theorem udivided289:Covers divided 127 39 132 42:=
  byIndex 40 udivided283 udivided288
private theorem udivided290:Covers divided 133 39 137 40:=
  extraCheck 317456245386707057 rfl (by decide) (by unfold Allows; decide)
private theorem udivided291:Covers divided 133 41 137 42:=
  empty_tile (by decide)
private theorem udivided292:Covers divided 133 39 137 42:=
  byIndex 40 udivided290 udivided291
private theorem udivided293:Covers divided 127 39 137 42:=
  byTotal 132 udivided289 udivided292
private theorem udivided294:Covers divided 138 39 140 40:=
  extraCheck 324140919068286948 rfl (by decide) (by unfold Allows; decide)
private theorem udivided295:Covers divided 141 39 142 40:=
  empty_tile (by decide)
private theorem udivided296:Covers divided 138 39 142 40:=
  byTotal 140 udivided294 udivided295
private theorem udivided297:Covers divided 143 39 147 40:=
  empty_tile (by decide)
private theorem udivided298:Covers divided 138 39 147 40:=
  byTotal 142 udivided296 udivided297
private theorem udivided299:Covers divided 138 41 147 42:=
  empty_tile (by decide)
private theorem udivided300:Covers divided 138 39 147 42:=
  byIndex 40 udivided298 udivided299
private theorem udivided301:Covers divided 127 39 147 42:=
  byTotal 137 udivided293 udivided300
private theorem udivided302:Covers divided 127 35 147 42:=
  byIndex 38 udivided282 udivided301
private theorem udivided303:Covers divided 148 35 152 36:=
  extraCheck 292993418344211308 rfl (by decide) (by unfold Allows; decide)
private theorem udivided304:Covers divided 153 35 157 36:=
  extraCheck 302327467972234428 rfl (by decide) (by unfold Allows; decide)
private theorem udivided305:Covers divided 148 35 157 36:=
  byTotal 152 udivided303 udivided304
private theorem udivided306:Covers divided 148 37 157 38:=
  extraCheck 313649570972544543 rfl (by decide) (by unfold Allows; decide)
private theorem udivided307:Covers divided 148 35 157 38:=
  byIndex 36 udivided305 udivided306
private theorem udivided308:Covers divided 158 35 160 35:=
  extraCheck 268515987342209779 rfl (by decide) (by unfold Allows; decide)
private theorem udivided309:Covers divided 158 36 160 36:=
  empty_tile (by decide)
private theorem udivided310:Covers divided 158 35 160 36:=
  byIndex 35 udivided308 udivided309
private theorem udivided311:Covers divided 161 35 162 36:=
  empty_tile (by decide)
private theorem udivided312:Covers divided 158 35 162 36:=
  byTotal 160 udivided310 udivided311
private theorem udivided313:Covers divided 163 35 167 36:=
  empty_tile (by decide)
private theorem udivided314:Covers divided 158 35 167 36:=
  byTotal 162 udivided312 udivided313
private theorem udivided315:Covers divided 158 37 167 38:=
  empty_tile (by decide)
private theorem udivided316:Covers divided 158 35 167 38:=
  byIndex 36 udivided314 udivided315
private theorem udivided317:Covers divided 148 35 167 38:=
  byTotal 157 udivided307 udivided316
private theorem udivided318:Covers divided 148 39 167 42:=
  empty_tile (by decide)
private theorem udivided319:Covers divided 148 35 167 42:=
  byIndex 38 udivided317 udivided318
private theorem udivided320:Covers divided 127 35 167 42:=
  byTotal 147 udivided302 udivided319
private theorem udivided321:Covers divided 127 43 167 50:=
  empty_tile (by decide)
private theorem udivided322:Covers divided 127 35 167 50:=
  byIndex 42 udivided320 udivided321
private theorem udivided323:Covers divided 85 35 167 50:=
  byTotal 126 udivided281 udivided322
private theorem udivided324:Covers divided 85 51 167 66:=
  empty_tile (by decide)
private theorem udivided325:Covers divided 85 35 167 66:=
  byIndex 50 udivided323 udivided324
private theorem udivided326:Covers divided 1 35 167 66:=
  byTotal 84 udivided240 udivided325
private theorem udivided327:Covers divided 1 3 167 66:=
  byIndex 34 udivided205 udivided326
private theorem udivided328:Covers divided 168 3 209 10:=
  checked 169 40955599802285619 rfl (by decide) (by unfold Allows; decide)
private theorem udivided329:Covers divided 168 11 209 18:=
  byTotal 188 (checked 190 122875992643792979 rfl (by decide) (by unfold Allows; decide)) (checked 198 130852688049366503 rfl (by decide) (by unfold Allows; decide))
private theorem udivided330:Covers divided 168 3 209 18:=
  byIndex 10 udivided328 udivided329
private theorem udivided331:Covers divided 210 3 251 10:=
  checked 191 43407291063457954 rfl (by decide) (by unfold Allows; decide)
private theorem udivided332:Covers divided 210 11 230 18:=
  checked 205 138884840172592322 rfl (by decide) (by unfold Allows; decide)
private theorem udivided333:Covers divided 231 11 251 18:=
  checked 211 147082698365869375 rfl (by decide) (by unfold Allows; decide)
private theorem udivided334:Covers divided 210 11 251 18:=
  byTotal 230 udivided332 udivided333
private theorem udivided335:Covers divided 210 3 251 18:=
  byIndex 10 udivided331 udivided334
private theorem udivided336:Covers divided 168 3 251 18:=
  byTotal 209 udivided330 udivided335
private theorem udivided337:Covers divided 168 19 188 22:=
  checked 204 160936462289858365 rfl (by decide) (by unfold Allows; decide)
private theorem udivided338:Covers divided 168 23 188 26:=
  checked 210 209362588831373553 rfl (by decide) (by unfold Allows; decide)
private theorem udivided339:Covers divided 168 19 188 26:=
  byIndex 22 udivided337 udivided338
private theorem udivided340:Covers divided 189 19 209 22:=
  checked 210 173489319907866164 rfl (by decide) (by unfold Allows; decide)
private theorem udivided341:Covers divided 189 23 209 26:=
  extraCheck 185714561681754423 rfl (by decide) (by unfold Allows; decide)
private theorem udivided342:Covers divided 189 19 209 26:=
  byIndex 22 udivided340 udivided341
private theorem udivided343:Covers divided 168 19 209 26:=
  byTotal 188 udivided339 udivided342
private theorem udivided344:Covers divided 168 27 188 30:=
  extraCheck 248902714914175340 rfl (by decide) (by unfold Allows; decide)
private theorem udivided345:Covers divided 168 31 173 32:=
  extraCheck 239718782443261619 rfl (by decide) (by unfold Allows; decide)
private theorem udivided346:Covers divided 168 33 173 34:=
  extraCheck 284059321361940568 rfl (by decide) (by unfold Allows; decide)
private theorem udivided347:Covers divided 168 31 173 34:=
  byIndex 32 udivided345 udivided346
private theorem udivided348:Covers divided 174 31 178 32:=
  extraCheck 246487548114447751 rfl (by decide) (by unfold Allows; decide)
private theorem udivided349:Covers divided 174 33 178 34:=
  empty_tile (by decide)
private theorem udivided350:Covers divided 174 31 178 34:=
  byIndex 32 udivided348 udivided349
private theorem udivided351:Covers divided 168 31 178 34:=
  byTotal 173 udivided347 udivided350
private theorem udivided352:Covers divided 179 31 188 32:=
  extraCheck 260025079456820013 rfl (by decide) (by unfold Allows; decide)
private theorem udivided353:Covers divided 179 33 188 34:=
  empty_tile (by decide)
private theorem udivided354:Covers divided 179 31 188 34:=
  byIndex 32 udivided352 udivided353
private theorem udivided355:Covers divided 168 31 188 34:=
  byTotal 178 udivided351 udivided354
private theorem udivided356:Covers divided 168 27 188 34:=
  byIndex 30 udivided344 udivided355
private theorem udivided357:Covers divided 189 27 194 28:=
  extraCheck 212550187547863816 rfl (by decide) (by unfold Allows; decide)
private theorem udivided358:Covers divided 189 29 194 30:=
  extraCheck 256681120693518640 rfl (by decide) (by unfold Allows; decide)
private theorem udivided359:Covers divided 189 27 194 30:=
  byIndex 28 udivided357 udivided358
private theorem udivided360:Covers divided 195 27 199 28:=
  extraCheck 217929603674295664 rfl (by decide) (by unfold Allows; decide)
private theorem udivided361:Covers divided 195 29 199 30:=
  empty_tile (by decide)
private theorem udivided362:Covers divided 195 27 199 30:=
  byIndex 28 udivided360 udivided361
private theorem udivided363:Covers divided 189 27 199 30:=
  byTotal 194 udivided359 udivided362
private theorem udivided364:Covers divided 200 27 209 30:=
  empty_tile (by decide)
private theorem udivided365:Covers divided 189 27 209 30:=
  byTotal 199 udivided363 udivided364
private theorem udivided366:Covers divided 189 31 209 34:=
  empty_tile (by decide)
private theorem udivided367:Covers divided 189 27 209 34:=
  byIndex 30 udivided365 udivided366
private theorem udivided368:Covers divided 168 27 209 34:=
  byTotal 188 udivided356 udivided367
private theorem udivided369:Covers divided 168 19 209 34:=
  byIndex 26 udivided343 udivided368
private theorem udivided370:Covers divided 210 19 230 22:=
  extraCheck 152418337921216450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided371:Covers divided 210 23 230 26:=
  extraCheck 204100722251175543 rfl (by decide) (by unfold Allows; decide)
private theorem udivided372:Covers divided 210 19 230 26:=
  byIndex 22 udivided370 udivided371
private theorem udivided373:Covers divided 231 19 251 22:=
  extraCheck 166179188502941410 rfl (by decide) (by unfold Allows; decide)
private theorem udivided374:Covers divided 231 23 251 26:=
  empty_tile (by decide)
private theorem udivided375:Covers divided 231 19 251 26:=
  byIndex 22 udivided373 udivided374
private theorem udivided376:Covers divided 210 19 251 26:=
  byTotal 230 udivided372 udivided375
private theorem udivided377:Covers divided 210 27 251 34:=
  empty_tile (by decide)
private theorem udivided378:Covers divided 210 19 251 34:=
  byIndex 26 udivided376 udivided377
private theorem udivided379:Covers divided 168 19 251 34:=
  byTotal 209 udivided369 udivided378
private theorem udivided380:Covers divided 168 3 251 34:=
  byIndex 18 udivided336 udivided379
private theorem udivided381:Covers divided 252 3 293 10:=
  checked 206 46908925481186098 rfl (by decide) (by unfold Allows; decide)
private theorem udivided382:Covers divided 252 11 293 18:=
  extraCheck 137722503284074100 rfl (by decide) (by unfold Allows; decide)
private theorem udivided383:Covers divided 252 3 293 18:=
  byIndex 10 udivided381 udivided382
private theorem udivided384:Covers divided 294 3 334 10:=
  extraCheck 41899713726362443 rfl (by decide) (by unfold Allows; decide)
private theorem udivided385:Covers divided 294 11 334 18:=
  empty_tile (by decide)
private theorem udivided386:Covers divided 294 3 334 18:=
  byIndex 10 udivided384 udivided385
private theorem udivided387:Covers divided 252 3 334 18:=
  byTotal 293 udivided383 udivided386
private theorem udivided388:Covers divided 252 19 334 34:=
  empty_tile (by decide)
private theorem udivided389:Covers divided 252 3 334 34:=
  byIndex 18 udivided387 udivided388
private theorem udivided390:Covers divided 168 3 334 34:=
  byTotal 251 udivided380 udivided389
private theorem udivided391:Covers divided 168 35 334 66:=
  empty_tile (by decide)
private theorem udivided392:Covers divided 168 3 334 66:=
  byIndex 34 udivided390 udivided391
private theorem udivided393:Covers divided 1 3 334 66:=
  byTotal 167 udivided327 udivided392
private theorem ldivided1:LowCovers divided 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem ldivided2:LowCovers divided 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem ldivided3:LowCovers divided 1 2 167 34:=
  lowTotal 84 ldivided1 ldivided2
private theorem ldivided4:LowCovers divided 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem ldivided5:LowCovers divided 1 2 167 66:=
  lowIndex 34 ldivided3 ldivided4
private theorem ldivided6:LowCovers divided 168 2 334 34:=
  checkedLow 41040986257934375 rfl (by unfold Allows; decide)
private theorem ldivided7:LowCovers divided 168 35 334 66:=
  lowEmpty (by decide)
private theorem ldivided8:LowCovers divided 168 2 334 66:=
  lowIndex 34 ldivided6 ldivided7
private theorem ldivided9:LowCovers divided 1 2 334 66:=
  lowTotal 167 ldivided5 ldivided8
theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨udivided393,ldivided9⟩

private theorem utilted1:Covers tilted 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem utilted2:Covers tilted 12 3 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem utilted3:Covers tilted 1 3 21 6:=
  byTotal 11 utilted1 utilted2
private theorem utilted4:Covers tilted 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem utilted5:Covers tilted 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem utilted6:Covers tilted 12 9 21 10:=
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
private theorem utilted7:Covers tilted 12 7 21 10:=
  byIndex 8 utilted5 utilted6
private theorem utilted8:Covers tilted 1 7 21 10:=
  byTotal 11 utilted4 utilted7
private theorem utilted9:Covers tilted 1 3 21 10:=
  byIndex 6 utilted3 utilted8
private theorem utilted10:Covers tilted 22 3 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem utilted11:Covers tilted 28 3 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem utilted12:Covers tilted 22 3 32 6:=
  byTotal 27 utilted10 utilted11
private theorem utilted13:Covers tilted 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem utilted14:Covers tilted 33 5 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem utilted15:Covers tilted 33 3 42 6:=
  byIndex 4 utilted13 utilted14
private theorem utilted16:Covers tilted 22 3 42 6:=
  byTotal 32 utilted12 utilted15
private theorem utilted17:Covers tilted 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem utilted18:Covers tilted 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem utilted19:Covers tilted 25 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem utilted20:Covers tilted 25 10 27 10:=
  checked 15 74740380993871260 rfl (by decide) (by unfold Allows; decide)
private theorem utilted21:Covers tilted 25 9 27 10:=
  byIndex 9 utilted19 utilted20
private theorem utilted22:Covers tilted 22 9 27 10:=
  byTotal 24 utilted18 utilted21
private theorem utilted23:Covers tilted 22 7 27 10:=
  byIndex 8 utilted17 utilted22
private theorem utilted24:Covers tilted 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem utilted25:Covers tilted 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem utilted26:Covers tilted 29 9 29 9:=
  checked 15 74708220371489840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted27:Covers tilted 28 9 29 9:=
  byTotal 28 utilted25 utilted26
private theorem utilted28:Covers tilted 30 9 30 9:=
  ninthCheck 44607240688158720 71286284185749581 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)
private theorem utilted29:Covers tilted 28 9 30 9:=
  byTotal 29 utilted27 utilted28
private theorem utilted30:Covers tilted 28 10 30 10:=
  byTotal 29 (byTotal 28 (checked 15 77442645185836900 rfl (by decide) (by unfold Allows; decide)) (checked 17 68695636609545034 rfl (by decide) (by unfold Allows; decide))) (checked 20 58480357813954009 rfl (by decide) (by unfold Allows; decide))
private theorem utilted31:Covers tilted 28 9 30 10:=
  byIndex 9 utilted29 utilted30
private theorem utilted32:Covers tilted 31 9 32 10:=
  byIndex 9 (ninthCheck 47575374232082840 75935984179113655 rfl rfl (by decide) (by unfold Allows; decide) (by unfold Allows; decide)) (checked 23 52951021172219676 rfl (by decide) (by unfold Allows; decide))
private theorem utilted33:Covers tilted 28 9 32 10:=
  byTotal 30 utilted31 utilted32
private theorem utilted34:Covers tilted 28 7 32 10:=
  byIndex 8 utilted24 utilted33
private theorem utilted35:Covers tilted 22 7 32 10:=
  byTotal 27 utilted23 utilted34
private theorem utilted36:Covers tilted 33 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem utilted37:Covers tilted 33 9 42 10:=
  byTotal 37 (byTotal 35 (byIndex 9 (dualCheck 17 76988353157076925 Duo.p2 rfl (by decide) (by unfold Allows; decide)) (checked 29 44473151321352175 rfl (by decide) (by unfold Allows; decide))) (checked 23 61057813748116596 rfl (by decide) (by unfold Allows; decide))) (checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide))
private theorem utilted38:Covers tilted 33 7 42 10:=
  byIndex 8 utilted36 utilted37
private theorem utilted39:Covers tilted 22 7 42 10:=
  byTotal 32 utilted35 utilted38
private theorem utilted40:Covers tilted 22 3 42 10:=
  byIndex 6 utilted16 utilted39
private theorem utilted41:Covers tilted 1 3 42 10:=
  byTotal 21 utilted9 utilted40
private theorem utilted42:Covers tilted 1 11 3 12:=
  empty_tile (by decide)
private theorem utilted43:Covers tilted 4 11 6 12:=
  checked 14 65158392502178007 rfl (by decide) (by unfold Allows; decide)
private theorem utilted44:Covers tilted 1 11 6 12:=
  byTotal 3 utilted42 utilted43
private theorem utilted45:Covers tilted 1 13 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem utilted46:Covers tilted 1 11 6 14:=
  byIndex 12 utilted44 utilted45
private theorem utilted47:Covers tilted 7 11 9 11:=
  checked 14 37753485580366014 rfl (by decide) (by unfold Allows; decide)
private theorem utilted48:Covers tilted 7 12 9 12:=
  checked 15 64206453380302280 rfl (by decide) (by unfold Allows; decide)
private theorem utilted49:Covers tilted 7 11 9 12:=
  byIndex 11 utilted47 utilted48
private theorem utilted50:Covers tilted 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem utilted51:Covers tilted 10 12 11 12:=
  checked 15 67191737993617240 rfl (by decide) (by unfold Allows; decide)
private theorem utilted52:Covers tilted 10 11 11 12:=
  byIndex 11 utilted50 utilted51
private theorem utilted53:Covers tilted 7 11 11 12:=
  byTotal 9 utilted49 utilted52
private theorem utilted54:Covers tilted 7 13 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted55:Covers tilted 7 11 11 14:=
  byIndex 12 utilted53 utilted54
private theorem utilted56:Covers tilted 1 11 11 14:=
  byTotal 6 utilted46 utilted55
private theorem utilted57:Covers tilted 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem utilted58:Covers tilted 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem utilted59:Covers tilted 12 11 14 12:=
  byIndex 11 utilted57 utilted58
private theorem utilted60:Covers tilted 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem utilted61:Covers tilted 15 12 16 12:=
  checked 15 76727562525926080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted62:Covers tilted 15 11 16 12:=
  byIndex 11 utilted60 utilted61
private theorem utilted63:Covers tilted 12 11 16 12:=
  byTotal 14 utilted59 utilted62
private theorem utilted64:Covers tilted 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem utilted65:Covers tilted 17 12 19 12:=
  byTotal 18 (dualCheck 16 79091058433371396 Duo.p1 rfl (by decide) (by unfold Allows; decide)) (checked 17 77279304592513268 rfl (by decide) (by unfold Allows; decide))
private theorem utilted66:Covers tilted 17 11 19 12:=
  byIndex 11 utilted64 utilted65
private theorem utilted67:Covers tilted 20 11 21 11:=
  checked 14 68175350491537440 rfl (by decide) (by unfold Allows; decide)
private theorem utilted68:Covers tilted 20 12 21 12:=
  checked 20 69962545506935350 rfl (by decide) (by unfold Allows; decide)
private theorem utilted69:Covers tilted 20 11 21 12:=
  byIndex 11 utilted67 utilted68
private theorem utilted70:Covers tilted 17 11 21 12:=
  byTotal 19 utilted66 utilted69
private theorem utilted71:Covers tilted 12 11 21 12:=
  byTotal 16 utilted63 utilted70
private theorem utilted72:Covers tilted 12 13 21 14:=
  byTotal 16 (byTotal 14 (checked 15 79899025728160280 rfl (by decide) (by unfold Allows; decide)) (checked 20 60210739164273628 rfl (by decide) (by unfold Allows; decide))) (checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide))
private theorem utilted73:Covers tilted 12 11 21 14:=
  byIndex 12 utilted71 utilted72
private theorem utilted74:Covers tilted 1 11 21 14:=
  byTotal 11 utilted56 utilted73
private theorem utilted75:Covers tilted 1 15 3 16:=
  empty_tile (by decide)
private theorem utilted76:Covers tilted 4 15 6 16:=
  byIndex 15 (byTotal 5 (byTotal 4 (empty_tile (by decide)) (checked 20 76471964113720658 rfl (by decide) (by unfold Allows; decide))) (checked 23 66400400405062968 rfl (by decide) (by unfold Allows; decide))) (checked 33 46796096994268168 rfl (by decide) (by unfold Allows; decide))
private theorem utilted77:Covers tilted 1 15 6 16:=
  byTotal 3 utilted75 utilted76
private theorem utilted78:Covers tilted 1 17 6 18:=
  checked 38 63197459587630779 rfl (by decide) (by unfold Allows; decide)
private theorem utilted79:Covers tilted 1 15 6 18:=
  byIndex 16 utilted77 utilted78
private theorem utilted80:Covers tilted 7 15 11 18:=
  byIndex 16 (checked 26 67122000029047210 rfl (by decide) (by unfold Allows; decide)) (checked 54 47321389044612244 rfl (by decide) (by unfold Allows; decide))
private theorem utilted81:Covers tilted 1 15 11 18:=
  byTotal 6 utilted79 utilted80
private theorem utilted82:Covers tilted 12 15 21 18:=
  checked 41 74114482965566286 rfl (by decide) (by unfold Allows; decide)
private theorem utilted83:Covers tilted 1 15 21 18:=
  byTotal 11 utilted81 utilted82
private theorem utilted84:Covers tilted 1 11 21 18:=
  byIndex 14 utilted74 utilted83
private theorem utilted85:Covers tilted 22 11 27 12:=
  byTotal 24 (byIndex 11 (checked 14 77620247941621680 rfl (by decide) (by unfold Allows; decide)) (checked 26 58719251634868424 rfl (by decide) (by unfold Allows; decide))) (byIndex 11 (checked 20 56336270547574418 rfl (by decide) (by unfold Allows; decide)) (checked 35 47241321924563955 rfl (by decide) (by unfold Allows; decide)))
private theorem utilted86:Covers tilted 22 13 27 14:=
  checked 41 44196838497959810 rfl (by decide) (by unfold Allows; decide)
private theorem utilted87:Covers tilted 22 11 27 14:=
  byIndex 12 utilted85 utilted86
private theorem utilted88:Covers tilted 28 11 32 14:=
  checked 29 76062115306980092 rfl (by decide) (by unfold Allows; decide)
private theorem utilted89:Covers tilted 22 11 32 14:=
  byTotal 27 utilted87 utilted88
private theorem utilted90:Covers tilted 33 11 42 14:=
  checked 44 62777689465841502 rfl (by decide) (by unfold Allows; decide)
private theorem utilted91:Covers tilted 22 11 42 14:=
  byTotal 32 utilted89 utilted90
private theorem utilted92:Covers tilted 22 15 42 18:=
  checked 66 84594365462998194 rfl (by decide) (by unfold Allows; decide)
private theorem utilted93:Covers tilted 22 11 42 18:=
  byIndex 14 utilted91 utilted92
private theorem utilted94:Covers tilted 1 11 42 18:=
  byTotal 21 utilted84 utilted93
private theorem utilted95:Covers tilted 1 3 42 18:=
  byIndex 10 utilted41 utilted94
private theorem utilted96:Covers tilted 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem utilted97:Covers tilted 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem utilted98:Covers tilted 43 3 48 6:=
  byIndex 4 utilted96 utilted97
private theorem utilted99:Covers tilted 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem utilted100:Covers tilted 49 5 53 6:=
  checked 14 64964348440481541 rfl (by decide) (by unfold Allows; decide)
private theorem utilted101:Covers tilted 49 3 53 6:=
  byIndex 4 utilted99 utilted100
private theorem utilted102:Covers tilted 43 3 53 6:=
  byTotal 48 utilted98 utilted101
private theorem utilted103:Covers tilted 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem utilted104:Covers tilted 54 5 63 6:=
  checked 17 60639747138152640 rfl (by decide) (by unfold Allows; decide)
private theorem utilted105:Covers tilted 54 3 63 6:=
  byIndex 4 utilted103 utilted104
private theorem utilted106:Covers tilted 43 3 63 6:=
  byTotal 53 utilted102 utilted105
private theorem utilted107:Covers tilted 43 7 48 10:=
  byIndex 8 (checked 14 71488610342554429 rfl (by decide) (by unfold Allows; decide)) (checked 44 38484271909799912 rfl (by decide) (by unfold Allows; decide))
private theorem utilted108:Covers tilted 49 7 53 10:=
  checked 33 57999699993991160 rfl (by decide) (by unfold Allows; decide)
private theorem utilted109:Covers tilted 43 7 53 10:=
  byTotal 48 utilted107 utilted108
private theorem utilted110:Covers tilted 54 7 63 10:=
  checked 47 46915061428536627 rfl (by decide) (by unfold Allows; decide)
private theorem utilted111:Covers tilted 43 7 63 10:=
  byTotal 53 utilted109 utilted110
private theorem utilted112:Covers tilted 43 3 63 10:=
  byIndex 6 utilted106 utilted111
private theorem utilted113:Covers tilted 64 3 84 6:=
  byTotal 74 (byTotal 69 (checked 17 66397545441960068 rfl (by decide) (by unfold Allows; decide)) (checked 35 31148123429120655 rfl (by decide) (by unfold Allows; decide))) (checked 49 24588882104797846 rfl (by decide) (by unfold Allows; decide))
private theorem utilted114:Covers tilted 64 7 84 10:=
  checked 71 40371077635749307 rfl (by decide) (by unfold Allows; decide)
private theorem utilted115:Covers tilted 64 3 84 10:=
  byIndex 6 utilted113 utilted114
private theorem utilted116:Covers tilted 43 3 84 10:=
  byTotal 63 utilted112 utilted115
private theorem utilted117:Covers tilted 43 11 63 14:=
  checked 69 57970497505262756 rfl (by decide) (by unfold Allows; decide)
private theorem utilted118:Covers tilted 43 15 63 18:=
  checked 105 77136358523588894 rfl (by decide) (by unfold Allows; decide)
private theorem utilted119:Covers tilted 43 11 63 18:=
  byIndex 14 utilted117 utilted118
private theorem utilted120:Covers tilted 64 11 84 18:=
  checked 107 100061270333108155 rfl (by decide) (by unfold Allows; decide)
private theorem utilted121:Covers tilted 43 11 84 18:=
  byTotal 63 utilted119 utilted120
private theorem utilted122:Covers tilted 43 3 84 18:=
  byIndex 10 utilted116 utilted121
private theorem utilted123:Covers tilted 1 3 84 18:=
  byTotal 42 utilted95 utilted122
private theorem utilted124:Covers tilted 1 19 21 26:=
  checked 64 105721649322340705 rfl (by decide) (by unfold Allows; decide)
private theorem utilted125:Covers tilted 22 19 42 26:=
  checked 104 101294152700561341 rfl (by decide) (by unfold Allows; decide)
private theorem utilted126:Covers tilted 1 19 42 26:=
  byTotal 21 utilted124 utilted125
private theorem utilted127:Covers tilted 1 27 42 34:=
  checked 129 153001807729549441 rfl (by decide) (by unfold Allows; decide)
private theorem utilted128:Covers tilted 1 19 42 34:=
  byIndex 26 utilted126 utilted127
private theorem utilted129:Covers tilted 43 19 63 26:=
  checked 131 117130664142474731 rfl (by decide) (by unfold Allows; decide)
private theorem utilted130:Covers tilted 64 19 84 26:=
  checked 152 132582151662529098 rfl (by decide) (by unfold Allows; decide)
private theorem utilted131:Covers tilted 43 19 84 26:=
  byTotal 63 utilted129 utilted130
private theorem utilted132:Covers tilted 43 27 63 34:=
  checked 166 171666918185695219 rfl (by decide) (by unfold Allows; decide)
private theorem utilted133:Covers tilted 64 27 84 34:=
  byIndex 30 (checked 178 168833981813559395 rfl (by decide) (by unfold Allows; decide)) (checked 188 198298311106018441 rfl (by decide) (by unfold Allows; decide))
private theorem utilted134:Covers tilted 43 27 84 34:=
  byTotal 63 utilted132 utilted133
private theorem utilted135:Covers tilted 43 19 84 34:=
  byIndex 26 utilted131 utilted134
private theorem utilted136:Covers tilted 1 19 84 34:=
  byTotal 42 utilted128 utilted135
private theorem utilted137:Covers tilted 1 3 84 34:=
  byIndex 18 utilted123 utilted136
private theorem utilted138:Covers tilted 85 3 126 10:=
  checked 73 58673920456880506 rfl (by decide) (by unfold Allows; decide)
private theorem utilted139:Covers tilted 85 11 126 18:=
  checked 133 119102301577827769 rfl (by decide) (by unfold Allows; decide)
private theorem utilted140:Covers tilted 85 3 126 18:=
  byIndex 10 utilted138 utilted139
private theorem utilted141:Covers tilted 127 3 167 10:=
  checked 136 40877356499464137 rfl (by decide) (by unfold Allows; decide)
private theorem utilted142:Covers tilted 127 11 167 18:=
  checked 168 123874830782740037 rfl (by decide) (by unfold Allows; decide)
private theorem utilted143:Covers tilted 127 3 167 18:=
  byIndex 10 utilted141 utilted142
private theorem utilted144:Covers tilted 85 3 167 18:=
  byTotal 126 utilted140 utilted143
private theorem utilted145:Covers tilted 85 19 126 26:=
  byTotal 105 (checked 167 149492415763395766 rfl (by decide) (by unfold Allows; decide)) (checked 179 166356657799300999 rfl (by decide) (by unfold Allows; decide))
private theorem utilted146:Covers tilted 85 27 105 30:=
  checked 189 196758449765309651 rfl (by decide) (by unfold Allows; decide)
private theorem utilted147:Covers tilted 85 31 105 34:=
  checked 197 233962203324528364 rfl (by decide) (by unfold Allows; decide)
private theorem utilted148:Covers tilted 85 27 105 34:=
  byIndex 30 utilted146 utilted147
private theorem utilted149:Covers tilted 106 27 126 30:=
  checked 197 224990703584135547 rfl (by decide) (by unfold Allows; decide)
private theorem utilted150:Covers tilted 106 31 126 34:=
  byTotal 116 (checked 204 248495687073661350 rfl (by decide) (by unfold Allows; decide)) (checked 207 265157584976978401 rfl (by decide) (by unfold Allows; decide))
private theorem utilted151:Covers tilted 106 27 126 34:=
  byIndex 30 utilted149 utilted150
private theorem utilted152:Covers tilted 85 27 126 34:=
  byTotal 105 utilted148 utilted151
private theorem utilted153:Covers tilted 85 19 126 34:=
  byIndex 26 utilted145 utilted152
private theorem utilted154:Covers tilted 127 19 167 26:=
  checked 189 207398066132334707 rfl (by decide) (by unfold Allows; decide)
private theorem utilted155:Covers tilted 127 27 147 30:=
  checked 204 252235429523865657 rfl (by decide) (by unfold Allows; decide)
private theorem utilted156:Covers tilted 127 31 137 34:=
  byTotal 132 (checked 210 273327806161363242 rfl (by decide) (by unfold Allows; decide)) (checked 211 281976504769956838 rfl (by decide) (by unfold Allows; decide))
private theorem utilted157:Covers tilted 138 31 147 32:=
  checked 213 252242814508815609 rfl (by decide) (by unfold Allows; decide)
private theorem utilted158:Covers tilted 138 33 147 34:=
  extraCheck 242454159172388744 rfl (by decide) (by unfold Allows; decide)
private theorem utilted159:Covers tilted 138 31 147 34:=
  byIndex 32 utilted157 utilted158
private theorem utilted160:Covers tilted 127 31 147 34:=
  byTotal 137 utilted156 utilted159
private theorem utilted161:Covers tilted 127 27 147 34:=
  byIndex 30 utilted155 utilted160
private theorem utilted162:Covers tilted 148 27 167 30:=
  byTotal 157 (checked 210 261144926710371278 rfl (by decide) (by unfold Allows; decide)) (checked 213 273403230113317677 rfl (by decide) (by unfold Allows; decide))
private theorem utilted163:Covers tilted 148 31 167 34:=
  extraCheck 274458130087428608 rfl (by decide) (by unfold Allows; decide)
private theorem utilted164:Covers tilted 148 27 167 34:=
  byIndex 30 utilted162 utilted163
private theorem utilted165:Covers tilted 127 27 167 34:=
  byTotal 147 utilted161 utilted164
private theorem utilted166:Covers tilted 127 19 167 34:=
  byIndex 26 utilted154 utilted165
private theorem utilted167:Covers tilted 85 19 167 34:=
  byTotal 126 utilted153 utilted166
private theorem utilted168:Covers tilted 85 3 167 34:=
  byIndex 18 utilted144 utilted167
private theorem utilted169:Covers tilted 1 3 167 34:=
  byTotal 84 utilted137 utilted168
private theorem utilted170:Covers tilted 1 35 42 42:=
  byTotal 21 (checked 164 176253385608958184 rfl (by decide) (by unfold Allows; decide)) (checked 177 189560697676005966 rfl (by decide) (by unfold Allows; decide))
private theorem utilted171:Covers tilted 1 43 21 50:=
  checked 187 232547550919324168 rfl (by decide) (by unfold Allows; decide)
private theorem utilted172:Covers tilted 22 43 42 50:=
  checked 195 254196469991386252 rfl (by decide) (by unfold Allows; decide)
private theorem utilted173:Covers tilted 1 43 42 50:=
  byTotal 21 utilted171 utilted172
private theorem utilted174:Covers tilted 1 35 42 50:=
  byIndex 42 utilted170 utilted173
private theorem utilted175:Covers tilted 43 35 63 38:=
  checked 188 184373186627630553 rfl (by decide) (by unfold Allows; decide)
private theorem utilted176:Covers tilted 43 39 63 42:=
  checked 196 234946749023564746 rfl (by decide) (by unfold Allows; decide)
private theorem utilted177:Covers tilted 43 35 63 42:=
  byIndex 38 utilted175 utilted176
private theorem utilted178:Covers tilted 64 35 84 38:=
  checked 196 231280999995911166 rfl (by decide) (by unfold Allows; decide)
private theorem utilted179:Covers tilted 64 39 74 42:=
  checked 203 262919154707523400 rfl (by decide) (by unfold Allows; decide)
private theorem utilted180:Covers tilted 75 39 84 42:=
  byIndex 40 (checked 206 254356300555704788 rfl (by decide) (by unfold Allows; decide)) (checked 209 287207954173044272 rfl (by decide) (by unfold Allows; decide))
private theorem utilted181:Covers tilted 64 39 84 42:=
  byTotal 74 utilted179 utilted180
private theorem utilted182:Covers tilted 64 35 84 42:=
  byIndex 38 utilted178 utilted181
private theorem utilted183:Covers tilted 43 35 84 42:=
  byTotal 63 utilted177 utilted182
private theorem utilted184:Covers tilted 43 43 63 46:=
  checked 203 266118293749957002 rfl (by decide) (by unfold Allows; decide)
private theorem utilted185:Covers tilted 43 47 63 50:=
  checked 209 299951564357327587 rfl (by decide) (by unfold Allows; decide)
private theorem utilted186:Covers tilted 43 43 63 50:=
  byIndex 46 utilted184 utilted185
private theorem utilted187:Covers tilted 64 43 74 46:=
  byTotal 69 (checked 209 280696303703717367 rfl (by decide) (by unfold Allows; decide)) (checked 211 296425905803418711 rfl (by decide) (by unfold Allows; decide))
private theorem utilted188:Covers tilted 75 43 84 44:=
  checked 212 292334518484075191 rfl (by decide) (by unfold Allows; decide)
private theorem utilted189:Covers tilted 75 45 84 46:=
  extraCheck 267655938592284636 rfl (by decide) (by unfold Allows; decide)
private theorem utilted190:Covers tilted 75 43 84 46:=
  byIndex 44 utilted188 utilted189
private theorem utilted191:Covers tilted 64 43 84 46:=
  byTotal 74 utilted187 utilted190
private theorem utilted192:Covers tilted 64 47 69 50:=
  checked 214 317963140319212497 rfl (by decide) (by unfold Allows; decide)
private theorem utilted193:Covers tilted 70 47 74 50:=
  extraCheck 276089020201315824 rfl (by decide) (by unfold Allows; decide)
private theorem utilted194:Covers tilted 64 47 74 50:=
  byTotal 69 utilted192 utilted193
private theorem utilted195:Covers tilted 75 47 84 50:=
  extraCheck 310195843558744099 rfl (by decide) (by unfold Allows; decide)
private theorem utilted196:Covers tilted 64 47 84 50:=
  byTotal 74 utilted194 utilted195
private theorem utilted197:Covers tilted 64 43 84 50:=
  byIndex 46 utilted191 utilted196
private theorem utilted198:Covers tilted 43 43 84 50:=
  byTotal 63 utilted186 utilted197
private theorem utilted199:Covers tilted 43 35 84 50:=
  byIndex 42 utilted183 utilted198
private theorem utilted200:Covers tilted 1 35 84 50:=
  byTotal 42 utilted174 utilted199
private theorem utilted201:Covers tilted 1 51 21 54:=
  checked 202 289889454723072233 rfl (by decide) (by unfold Allows; decide)
private theorem utilted202:Covers tilted 1 55 11 58:=
  empty_tile (by decide)
private theorem utilted203:Covers tilted 12 55 21 58:=
  byIndex 56 (checked 211 286239592924157591 rfl (by decide) (by unfold Allows; decide)) (checked 214 323731843384376425 rfl (by decide) (by unfold Allows; decide))
private theorem utilted204:Covers tilted 1 55 21 58:=
  byTotal 11 utilted202 utilted203
private theorem utilted205:Covers tilted 1 51 21 58:=
  byIndex 54 utilted201 utilted204
private theorem utilted206:Covers tilted 22 51 42 54:=
  byTotal 32 (checked 208 300863021451359894 rfl (by decide) (by unfold Allows; decide)) (checked 211 313957732713807080 rfl (by decide) (by unfold Allows; decide))
private theorem utilted207:Covers tilted 22 55 27 58:=
  byIndex 56 (checked 214 292481557973415334 rfl (by decide) (by unfold Allows; decide)) (checked 216 332073508497559787 rfl (by decide) (by unfold Allows; decide))
private theorem utilted208:Covers tilted 28 55 32 58:=
  extraCheck 280895196679063997 rfl (by decide) (by unfold Allows; decide)
private theorem utilted209:Covers tilted 22 55 32 58:=
  byTotal 27 utilted207 utilted208
private theorem utilted210:Covers tilted 33 55 42 58:=
  extraCheck 296495186099120683 rfl (by decide) (by unfold Allows; decide)
private theorem utilted211:Covers tilted 22 55 42 58:=
  byTotal 32 utilted209 utilted210
private theorem utilted212:Covers tilted 22 51 42 58:=
  byIndex 54 utilted206 utilted211
private theorem utilted213:Covers tilted 1 51 42 58:=
  byTotal 21 utilted205 utilted212
private theorem utilted214:Covers tilted 1 59 11 62:=
  empty_tile (by decide)
private theorem utilted215:Covers tilted 12 59 21 62:=
  extraCheck 309463339534194892 rfl (by decide) (by unfold Allows; decide)
private theorem utilted216:Covers tilted 1 59 21 62:=
  byTotal 11 utilted214 utilted215
private theorem utilted217:Covers tilted 1 63 11 66:=
  empty_tile (by decide)
private theorem utilted218:Covers tilted 12 63 21 64:=
  extraCheck 350492102411912524 rfl (by decide) (by unfold Allows; decide)
private theorem utilted219:Covers tilted 12 65 21 66:=
  empty_tile (by decide)
private theorem utilted220:Covers tilted 12 63 21 66:=
  byIndex 64 utilted218 utilted219
private theorem utilted221:Covers tilted 1 63 21 66:=
  byTotal 11 utilted217 utilted220
private theorem utilted222:Covers tilted 1 59 21 66:=
  byIndex 62 utilted216 utilted221
private theorem utilted223:Covers tilted 22 59 42 62:=
  extraCheck 345762445513935143 rfl (by decide) (by unfold Allows; decide)
private theorem utilted224:Covers tilted 22 63 42 66:=
  empty_tile (by decide)
private theorem utilted225:Covers tilted 22 59 42 66:=
  byIndex 62 utilted223 utilted224
private theorem utilted226:Covers tilted 1 59 42 66:=
  byTotal 21 utilted222 utilted225
private theorem utilted227:Covers tilted 1 51 42 66:=
  byIndex 58 utilted213 utilted226
private theorem utilted228:Covers tilted 43 51 53 54:=
  byTotal 48 (checked 214 319805600988804404 rfl (by decide) (by unfold Allows; decide)) (checked 215 326849652415609795 rfl (by decide) (by unfold Allows; decide))
private theorem utilted229:Covers tilted 54 51 63 54:=
  extraCheck 297423305766382072 rfl (by decide) (by unfold Allows; decide)
private theorem utilted230:Covers tilted 43 51 63 54:=
  byTotal 53 utilted228 utilted229
private theorem utilted231:Covers tilted 43 55 63 58:=
  extraCheck 337739240946881356 rfl (by decide) (by unfold Allows; decide)
private theorem utilted232:Covers tilted 43 51 63 58:=
  byIndex 54 utilted230 utilted231
private theorem utilted233:Covers tilted 64 51 74 54:=
  extraCheck 343626616530992286 rfl (by decide) (by unfold Allows; decide)
private theorem utilted234:Covers tilted 75 51 84 52:=
  extraCheck 346825262690054221 rfl (by decide) (by unfold Allows; decide)
private theorem utilted235:Covers tilted 75 53 84 54:=
  empty_tile (by decide)
private theorem utilted236:Covers tilted 75 51 84 54:=
  byIndex 52 utilted234 utilted235
private theorem utilted237:Covers tilted 64 51 84 54:=
  byTotal 74 utilted233 utilted236
private theorem utilted238:Covers tilted 64 55 84 58:=
  empty_tile (by decide)
private theorem utilted239:Covers tilted 64 51 84 58:=
  byIndex 54 utilted237 utilted238
private theorem utilted240:Covers tilted 43 51 84 58:=
  byTotal 63 utilted232 utilted239
private theorem utilted241:Covers tilted 43 59 84 66:=
  empty_tile (by decide)
private theorem utilted242:Covers tilted 43 51 84 66:=
  byIndex 58 utilted240 utilted241
private theorem utilted243:Covers tilted 1 51 84 66:=
  byTotal 42 utilted227 utilted242
private theorem utilted244:Covers tilted 1 35 84 66:=
  byIndex 50 utilted200 utilted243
private theorem utilted245:Covers tilted 85 35 105 38:=
  byTotal 95 (checked 203 250760005044647426 rfl (by decide) (by unfold Allows; decide)) (checked 207 270418757217206167 rfl (by decide) (by unfold Allows; decide))
private theorem utilted246:Covers tilted 85 39 90 40:=
  checked 209 267461116407118717 rfl (by decide) (by unfold Allows; decide)
private theorem utilted247:Covers tilted 85 41 90 42:=
  checked 212 301978196796806622 rfl (by decide) (by unfold Allows; decide)
private theorem utilted248:Covers tilted 85 39 90 42:=
  byIndex 40 utilted246 utilted247
private theorem utilted249:Covers tilted 91 39 95 40:=
  checked 211 278762215316098279 rfl (by decide) (by unfold Allows; decide)
private theorem utilted250:Covers tilted 91 41 95 42:=
  byTotal 93 (byIndex 41 (checked 213 275264732427558451 rfl (by decide) (by unfold Allows; decide)) (checked 215 307017667056487340 rfl (by decide) (by unfold Allows; decide))) (byIndex 41 (checked 214 279522015115656544 rfl (by decide) (by unfold Allows; decide)) (checked 215 313226164809451906 rfl (by decide) (by unfold Allows; decide)))
private theorem utilted251:Covers tilted 91 39 95 42:=
  byIndex 40 utilted249 utilted250
private theorem utilted252:Covers tilted 85 39 95 42:=
  byTotal 90 utilted248 utilted251
private theorem utilted253:Covers tilted 96 39 105 40:=
  byTotal 100 (checked 212 291234887998231715 rfl (by decide) (by unfold Allows; decide)) (checked 213 303588773321487690 rfl (by decide) (by unfold Allows; decide))
private theorem utilted254:Covers tilted 96 41 105 42:=
  extraCheck 281795191342649591 rfl (by decide) (by unfold Allows; decide)
private theorem utilted255:Covers tilted 96 39 105 42:=
  byIndex 40 utilted253 utilted254
private theorem utilted256:Covers tilted 85 39 105 42:=
  byTotal 95 utilted252 utilted255
private theorem utilted257:Covers tilted 85 35 105 42:=
  byIndex 38 utilted245 utilted256
private theorem utilted258:Covers tilted 106 35 116 38:=
  byTotal 111 (checked 209 282395542477370882 rfl (by decide) (by unfold Allows; decide)) (byIndex 36 (checked 211 281149805792371227 rfl (by decide) (by unfold Allows; decide)) (checked 214 287583860104401365 rfl (by decide) (by unfold Allows; decide)))
private theorem utilted259:Covers tilted 117 35 126 36:=
  byTotal 121 (checked 212 291371667265412456 rfl (by decide) (by unfold Allows; decide)) (byTotal 124 (checked 214 295484311709317517 rfl (by decide) (by unfold Allows; decide)) (checked 214 300067285839474840 rfl (by decide) (by unfold Allows; decide)))
private theorem utilted260:Covers tilted 117 37 126 38:=
  extraCheck 253643320252545409 rfl (by decide) (by unfold Allows; decide)
private theorem utilted261:Covers tilted 117 35 126 38:=
  byIndex 36 utilted259 utilted260
private theorem utilted262:Covers tilted 106 35 126 38:=
  byTotal 116 utilted258 utilted261
private theorem utilted263:Covers tilted 106 39 111 42:=
  extraCheck 297040768836415861 rfl (by decide) (by unfold Allows; decide)
private theorem utilted264:Covers tilted 112 39 116 42:=
  extraCheck 309745416747887753 rfl (by decide) (by unfold Allows; decide)
private theorem utilted265:Covers tilted 106 39 116 42:=
  byTotal 111 utilted263 utilted264
private theorem utilted266:Covers tilted 117 39 126 40:=
  extraCheck 292945775220914122 rfl (by decide) (by unfold Allows; decide)
private theorem utilted267:Covers tilted 117 41 121 42:=
  extraCheck 322450064659359645 rfl (by decide) (by unfold Allows; decide)
private theorem utilted268:Covers tilted 122 41 124 42:=
  extraCheck 330072853406242780 rfl (by decide) (by unfold Allows; decide)
private theorem utilted269:Covers tilted 125 41 126 42:=
  extraCheck 335154712570831537 rfl (by decide) (by unfold Allows; decide)
private theorem utilted270:Covers tilted 122 41 126 42:=
  byTotal 124 utilted268 utilted269
private theorem utilted271:Covers tilted 117 41 126 42:=
  byTotal 121 utilted267 utilted270
private theorem utilted272:Covers tilted 117 39 126 42:=
  byIndex 40 utilted266 utilted271
private theorem utilted273:Covers tilted 106 39 126 42:=
  byTotal 116 utilted265 utilted272
private theorem utilted274:Covers tilted 106 35 126 42:=
  byIndex 38 utilted262 utilted273
private theorem utilted275:Covers tilted 85 35 126 42:=
  byTotal 105 utilted257 utilted274
private theorem utilted276:Covers tilted 85 43 95 46:=
  extraCheck 300215512557997731 rfl (by decide) (by unfold Allows; decide)
private theorem utilted277:Covers tilted 96 43 105 44:=
  extraCheck 290947183315060127 rfl (by decide) (by unfold Allows; decide)
private theorem utilted278:Covers tilted 96 45 105 46:=
  extraCheck 329815125254100545 rfl (by decide) (by unfold Allows; decide)
private theorem utilted279:Covers tilted 96 43 105 46:=
  byIndex 44 utilted277 utilted278
private theorem utilted280:Covers tilted 85 43 105 46:=
  byTotal 95 utilted276 utilted279
private theorem utilted281:Covers tilted 85 47 90 50:=
  extraCheck 330659937573201064 rfl (by decide) (by unfold Allows; decide)
private theorem utilted282:Covers tilted 91 47 95 48:=
  extraCheck 338036181298802463 rfl (by decide) (by unfold Allows; decide)
private theorem utilted283:Covers tilted 91 49 95 50:=
  empty_tile (by decide)
private theorem utilted284:Covers tilted 91 47 95 50:=
  byIndex 48 utilted282 utilted283
private theorem utilted285:Covers tilted 85 47 95 50:=
  byTotal 90 utilted281 utilted284
private theorem utilted286:Covers tilted 96 47 98 47:=
  extraCheck 313728868614378313 rfl (by decide) (by unfold Allows; decide)
private theorem utilted287:Covers tilted 96 48 98 48:=
  empty_tile (by decide)
private theorem utilted288:Covers tilted 96 47 98 48:=
  byIndex 47 utilted286 utilted287
private theorem utilted289:Covers tilted 99 47 100 47:=
  extraCheck 319734951850809167 rfl (by decide) (by unfold Allows; decide)
private theorem utilted290:Covers tilted 99 48 100 48:=
  empty_tile (by decide)
private theorem utilted291:Covers tilted 99 47 100 48:=
  byIndex 47 utilted289 utilted290
private theorem utilted292:Covers tilted 96 47 100 48:=
  byTotal 98 utilted288 utilted291
private theorem utilted293:Covers tilted 101 47 105 48:=
  empty_tile (by decide)
private theorem utilted294:Covers tilted 96 47 105 48:=
  byTotal 100 utilted292 utilted293
private theorem utilted295:Covers tilted 96 49 105 50:=
  empty_tile (by decide)
private theorem utilted296:Covers tilted 96 47 105 50:=
  byIndex 48 utilted294 utilted295
private theorem utilted297:Covers tilted 85 47 105 50:=
  byTotal 95 utilted285 utilted296
private theorem utilted298:Covers tilted 85 43 105 50:=
  byIndex 46 utilted280 utilted297
private theorem utilted299:Covers tilted 106 43 111 44:=
  extraCheck 306675154760651807 rfl (by decide) (by unfold Allows; decide)
private theorem utilted300:Covers tilted 106 45 108 46:=
  extraCheck 338695009062931389 rfl (by decide) (by unfold Allows; decide)
private theorem utilted301:Covers tilted 109 45 111 45:=
  extraCheck 342381376092345603 rfl (by decide) (by unfold Allows; decide)
private theorem utilted302:Covers tilted 109 46 111 46:=
  empty_tile (by decide)
private theorem utilted303:Covers tilted 109 45 111 46:=
  byIndex 45 utilted301 utilted302
private theorem utilted304:Covers tilted 106 45 111 46:=
  byTotal 108 utilted300 utilted303
private theorem utilted305:Covers tilted 106 43 111 46:=
  byIndex 44 utilted299 utilted304
private theorem utilted306:Covers tilted 112 43 116 44:=
  extraCheck 319781797631978207 rfl (by decide) (by unfold Allows; decide)
private theorem utilted307:Covers tilted 112 45 116 46:=
  empty_tile (by decide)
private theorem utilted308:Covers tilted 112 43 116 46:=
  byIndex 44 utilted306 utilted307
private theorem utilted309:Covers tilted 106 43 116 46:=
  byTotal 111 utilted305 utilted308
private theorem utilted310:Covers tilted 117 43 121 44:=
  extraCheck 332888440503304607 rfl (by decide) (by unfold Allows; decide)
private theorem utilted311:Covers tilted 122 43 126 44:=
  empty_tile (by decide)
private theorem utilted312:Covers tilted 117 43 126 44:=
  byTotal 121 utilted310 utilted311
private theorem utilted313:Covers tilted 117 45 126 46:=
  empty_tile (by decide)
private theorem utilted314:Covers tilted 117 43 126 46:=
  byIndex 44 utilted312 utilted313
private theorem utilted315:Covers tilted 106 43 126 46:=
  byTotal 116 utilted309 utilted314
private theorem utilted316:Covers tilted 106 47 126 50:=
  empty_tile (by decide)
private theorem utilted317:Covers tilted 106 43 126 50:=
  byIndex 46 utilted315 utilted316
private theorem utilted318:Covers tilted 85 43 126 50:=
  byTotal 105 utilted298 utilted317
private theorem utilted319:Covers tilted 85 35 126 50:=
  byIndex 42 utilted275 utilted318
private theorem utilted320:Covers tilted 127 35 147 38:=
  extraCheck 294292715901577080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted321:Covers tilted 127 39 132 40:=
  extraCheck 306315122584073905 rfl (by decide) (by unfold Allows; decide)
private theorem utilted322:Covers tilted 127 41 129 41:=
  extraCheck 304747176227335465 rfl (by decide) (by unfold Allows; decide)
private theorem utilted323:Covers tilted 127 42 129 42:=
  empty_tile (by decide)
private theorem utilted324:Covers tilted 127 41 129 42:=
  byIndex 41 utilted322 utilted323
private theorem utilted325:Covers tilted 130 41 132 42:=
  empty_tile (by decide)
private theorem utilted326:Covers tilted 127 41 132 42:=
  byTotal 129 utilted324 utilted325
private theorem utilted327:Covers tilted 127 39 132 42:=
  byIndex 40 utilted321 utilted326
private theorem utilted328:Covers tilted 133 39 137 40:=
  extraCheck 317456245386707057 rfl (by decide) (by unfold Allows; decide)
private theorem utilted329:Covers tilted 133 41 137 42:=
  empty_tile (by decide)
private theorem utilted330:Covers tilted 133 39 137 42:=
  byIndex 40 utilted328 utilted329
private theorem utilted331:Covers tilted 127 39 137 42:=
  byTotal 132 utilted327 utilted330
private theorem utilted332:Covers tilted 138 39 142 40:=
  extraCheck 328597368189340209 rfl (by decide) (by unfold Allows; decide)
private theorem utilted333:Covers tilted 143 39 147 40:=
  empty_tile (by decide)
private theorem utilted334:Covers tilted 138 39 147 40:=
  byTotal 142 utilted332 utilted333
private theorem utilted335:Covers tilted 138 41 147 42:=
  empty_tile (by decide)
private theorem utilted336:Covers tilted 138 39 147 42:=
  byIndex 40 utilted334 utilted335
private theorem utilted337:Covers tilted 127 39 147 42:=
  byTotal 137 utilted331 utilted336
private theorem utilted338:Covers tilted 127 35 147 42:=
  byIndex 38 utilted320 utilted337
private theorem utilted339:Covers tilted 148 35 157 38:=
  extraCheck 313649570972544543 rfl (by decide) (by unfold Allows; decide)
private theorem utilted340:Covers tilted 158 35 167 36:=
  extraCheck 320995567228280667 rfl (by decide) (by unfold Allows; decide)
private theorem utilted341:Covers tilted 158 37 167 38:=
  empty_tile (by decide)
private theorem utilted342:Covers tilted 158 35 167 38:=
  byIndex 36 utilted340 utilted341
private theorem utilted343:Covers tilted 148 35 167 38:=
  byTotal 157 utilted339 utilted342
private theorem utilted344:Covers tilted 148 39 167 42:=
  empty_tile (by decide)
private theorem utilted345:Covers tilted 148 35 167 42:=
  byIndex 38 utilted343 utilted344
private theorem utilted346:Covers tilted 127 35 167 42:=
  byTotal 147 utilted338 utilted345
private theorem utilted347:Covers tilted 127 43 167 50:=
  empty_tile (by decide)
private theorem utilted348:Covers tilted 127 35 167 50:=
  byIndex 42 utilted346 utilted347
private theorem utilted349:Covers tilted 85 35 167 50:=
  byTotal 126 utilted319 utilted348
private theorem utilted350:Covers tilted 85 51 167 66:=
  empty_tile (by decide)
private theorem utilted351:Covers tilted 85 35 167 66:=
  byIndex 50 utilted349 utilted350
private theorem utilted352:Covers tilted 1 35 167 66:=
  byTotal 84 utilted244 utilted351
private theorem utilted353:Covers tilted 1 3 167 66:=
  byIndex 34 utilted169 utilted352
private theorem utilted354:Covers tilted 168 3 209 18:=
  byIndex 10 (checked 169 40955599802285619 rfl (by decide) (by unfold Allows; decide)) (checked 190 136450664008697690 rfl (by decide) (by unfold Allows; decide))
private theorem utilted355:Covers tilted 210 3 251 18:=
  checked 191 162729793936706542 rfl (by decide) (by unfold Allows; decide)
private theorem utilted356:Covers tilted 168 3 251 18:=
  byTotal 209 utilted354 utilted355
private theorem utilted357:Covers tilted 168 19 209 26:=
  checked 204 239303838186937291 rfl (by decide) (by unfold Allows; decide)
private theorem utilted358:Covers tilted 168 27 188 30:=
  extraCheck 248902714914175340 rfl (by decide) (by unfold Allows; decide)
private theorem utilted359:Covers tilted 168 31 188 34:=
  extraCheck 308062299548220466 rfl (by decide) (by unfold Allows; decide)
private theorem utilted360:Covers tilted 168 27 188 34:=
  byIndex 30 utilted358 utilted359
private theorem utilted361:Covers tilted 189 27 209 30:=
  extraCheck 276127135141876888 rfl (by decide) (by unfold Allows; decide)
private theorem utilted362:Covers tilted 189 31 209 34:=
  empty_tile (by decide)
private theorem utilted363:Covers tilted 189 27 209 34:=
  byIndex 30 utilted361 utilted362
private theorem utilted364:Covers tilted 168 27 209 34:=
  byTotal 188 utilted360 utilted363
private theorem utilted365:Covers tilted 168 19 209 34:=
  byIndex 26 utilted357 utilted364
private theorem utilted366:Covers tilted 210 19 251 26:=
  extraCheck 222486882820596663 rfl (by decide) (by unfold Allows; decide)
private theorem utilted367:Covers tilted 210 27 251 34:=
  empty_tile (by decide)
private theorem utilted368:Covers tilted 210 19 251 34:=
  byIndex 26 utilted366 utilted367
private theorem utilted369:Covers tilted 168 19 251 34:=
  byTotal 209 utilted365 utilted368
private theorem utilted370:Covers tilted 168 3 251 34:=
  byIndex 18 utilted356 utilted369
private theorem utilted371:Covers tilted 252 3 334 18:=
  checked 206 200128946919259547 rfl (by decide) (by unfold Allows; decide)
private theorem utilted372:Covers tilted 252 19 334 34:=
  empty_tile (by decide)
private theorem utilted373:Covers tilted 252 3 334 34:=
  byIndex 18 utilted371 utilted372
private theorem utilted374:Covers tilted 168 3 334 34:=
  byTotal 251 utilted370 utilted373
private theorem utilted375:Covers tilted 168 35 334 66:=
  empty_tile (by decide)
private theorem utilted376:Covers tilted 168 3 334 66:=
  byIndex 34 utilted374 utilted375
private theorem utilted377:Covers tilted 1 3 334 66:=
  byTotal 167 utilted353 utilted376
private theorem ltilted1:LowCovers tilted 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem ltilted2:LowCovers tilted 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem ltilted3:LowCovers tilted 1 2 167 34:=
  lowTotal 84 ltilted1 ltilted2
private theorem ltilted4:LowCovers tilted 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem ltilted5:LowCovers tilted 1 2 167 66:=
  lowIndex 34 ltilted3 ltilted4
private theorem ltilted6:LowCovers tilted 168 2 334 34:=
  checkedLow 41040986257934375 rfl (by unfold Allows; decide)
private theorem ltilted7:LowCovers tilted 168 35 334 66:=
  lowEmpty (by decide)
private theorem ltilted8:LowCovers tilted 168 2 334 66:=
  lowIndex 34 ltilted6 ltilted7
private theorem ltilted9:LowCovers tilted 1 2 334 66:=
  lowTotal 167 ltilted5 ltilted8
theorem tilted_cert:Certified tilted ∧ LowCertified tilted:=
  ⟨utilted377,ltilted9⟩

private theorem uboosted1:Covers boosted 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted2:Covers boosted 11 3 19 4:=
  checked 14 5663151137479309 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted3:Covers boosted 11 5 19 6:=
  checked 14 23438409158476450 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted4:Covers boosted 11 3 19 6:=
  byIndex 4 uboosted2 uboosted3
private theorem uboosted5:Covers boosted 1 3 19 6:=
  byTotal 10 uboosted1 uboosted4
private theorem uboosted6:Covers boosted 1 7 19 10:=
  byTotal 10 (byIndex 8 (checked 14 15003953404160770 rfl (by decide) (by unfold Allows; decide)) (checked 65 6315391157755614 rfl (by decide) (by unfold Allows; decide))) (checked 65 10110773044975283 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted7:Covers boosted 1 3 19 10:=
  byIndex 6 uboosted5 uboosted6
private theorem uboosted8:Covers boosted 20 3 29 4:=
  checked 14 8684380630085127 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted9:Covers boosted 20 5 29 6:=
  checked 60 6759887671520392 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted10:Covers boosted 20 3 29 6:=
  byIndex 4 uboosted8 uboosted9
private theorem uboosted11:Covers boosted 30 3 38 6:=
  checked 60 8839848817516244 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted12:Covers boosted 20 3 38 6:=
  byTotal 29 uboosted10 uboosted11
private theorem uboosted13:Covers boosted 20 7 38 10:=
  checked 101 12374655324382945 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted14:Covers boosted 20 3 38 10:=
  byIndex 6 uboosted12 uboosted13
private theorem uboosted15:Covers boosted 1 3 38 10:=
  byTotal 19 uboosted7 uboosted14
private theorem uboosted16:Covers boosted 1 11 38 17:=
  checked 104 34753842349948933 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted17:Covers boosted 1 3 38 17:=
  byIndex 10 uboosted15 uboosted16
private theorem uboosted18:Covers boosted 39 3 57 10:=
  byIndex 6 (checked 98 7815159410096610 rfl (by decide) (by unfold Allows; decide)) (checked 148 12218337473722977 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted19:Covers boosted 58 3 75 10:=
  checked 146 16252159883059732 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted20:Covers boosted 39 3 75 10:=
  byTotal 57 uboosted18 uboosted19
private theorem uboosted21:Covers boosted 39 11 75 17:=
  checked 177 37716577973750190 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted22:Covers boosted 39 3 75 17:=
  byIndex 10 uboosted20 uboosted21
private theorem uboosted23:Covers boosted 1 3 75 17:=
  byTotal 38 uboosted17 uboosted22
private theorem uboosted24:Covers boosted 1 18 38 31:=
  checked 174 80621488025717416 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted25:Covers boosted 39 18 75 24:=
  checked 207 76412500772913154 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted26:Covers boosted 39 25 75 31:=
  checked 223 114299315418629701 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted27:Covers boosted 39 18 75 31:=
  byIndex 24 uboosted25 uboosted26
private theorem uboosted28:Covers boosted 1 18 75 31:=
  byTotal 38 uboosted24 uboosted27
private theorem uboosted29:Covers boosted 1 3 75 31:=
  byIndex 17 uboosted23 uboosted28
private theorem uboosted30:Covers boosted 76 3 94 10:=
  checked 174 16788514740791377 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted31:Covers boosted 95 3 113 10:=
  checked 193 17981466191034669 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted32:Covers boosted 76 3 113 10:=
  byTotal 94 uboosted30 uboosted31
private theorem uboosted33:Covers boosted 76 11 113 17:=
  checked 208 47130829047654467 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted34:Covers boosted 76 3 113 17:=
  byIndex 10 uboosted32 uboosted33
private theorem uboosted35:Covers boosted 114 3 132 6:=
  checked 207 8010114429787614 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted36:Covers boosted 114 7 132 10:=
  checked 217 18426827508573399 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted37:Covers boosted 114 3 132 10:=
  byIndex 6 uboosted35 uboosted36
private theorem uboosted38:Covers boosted 133 3 150 6:=
  checked 217 8634320257462922 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted39:Covers boosted 133 7 150 10:=
  checked 225 20092576096646025 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted40:Covers boosted 133 3 150 10:=
  byIndex 6 uboosted38 uboosted39
private theorem uboosted41:Covers boosted 114 3 150 10:=
  byTotal 132 uboosted37 uboosted40
private theorem uboosted42:Covers boosted 114 11 150 17:=
  checked 225 57050047486342576 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted43:Covers boosted 114 3 150 17:=
  byIndex 10 uboosted41 uboosted42
private theorem uboosted44:Covers boosted 76 3 150 17:=
  byTotal 113 uboosted34 uboosted43
private theorem uboosted45:Covers boosted 76 18 113 24:=
  checked 224 103672250976408434 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted46:Covers boosted 76 25 94 31:=
  checked 235 133330027696224585 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted47:Covers boosted 95 25 113 31:=
  byIndex 28 (checked 239 125837919262179629 rfl (by decide) (by unfold Allows; decide)) (checked 243 152967718257063840 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted48:Covers boosted 76 25 113 31:=
  byTotal 94 uboosted46 uboosted47
private theorem uboosted49:Covers boosted 76 18 113 31:=
  byIndex 24 uboosted45 uboosted48
private theorem uboosted50:Covers boosted 114 18 132 21:=
  checked 235 87050633645919537 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted51:Covers boosted 114 22 132 24:=
  checked 240 111573587766278637 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted52:Covers boosted 114 18 132 24:=
  byIndex 21 uboosted50 uboosted51
private theorem uboosted53:Covers boosted 133 18 150 21:=
  checked 240 96308822139195072 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted54:Covers boosted 133 22 150 24:=
  checked 243 124564244256915273 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted55:Covers boosted 133 18 150 24:=
  byIndex 21 uboosted53 uboosted54
private theorem uboosted56:Covers boosted 114 18 150 24:=
  byTotal 132 uboosted52 uboosted55
private theorem uboosted57:Covers boosted 114 25 132 28:=
  checked 243 143420658240899112 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted58:Covers boosted 114 29 132 31:=
  checked 246 175047252281839364 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted59:Covers boosted 114 25 132 31:=
  byIndex 28 uboosted57 uboosted58
private theorem uboosted60:Covers boosted 133 25 141 28:=
  checked 246 150759380841443386 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted61:Covers boosted 142 25 150 26:=
  checked 247 129178695037070830 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted62:Covers boosted 142 27 150 28:=
  checked 248 158605820653593556 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted63:Covers boosted 142 25 150 28:=
  byIndex 26 uboosted61 uboosted62
private theorem uboosted64:Covers boosted 133 25 150 28:=
  byTotal 141 uboosted60 uboosted63
private theorem uboosted65:Covers boosted 133 29 137 31:=
  dualCheck 271 162743794249729714 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted66:Covers boosted 138 29 141 30:=
  dualCheck 271 163599120798101256 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted67:Covers boosted 138 31 141 31:=
  checked 250 183157410138208525 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted68:Covers boosted 138 29 141 31:=
  byIndex 30 uboosted66 uboosted67
private theorem uboosted69:Covers boosted 133 29 141 31:=
  byTotal 137 uboosted65 uboosted68
private theorem uboosted70:Covers boosted 142 29 144 29:=
  checked 250 154795764674949573 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted71:Covers boosted 142 30 144 30:=
  checked 250 182773159303833860 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted72:Covers boosted 142 29 144 30:=
  byIndex 29 uboosted70 uboosted71
private theorem uboosted73:Covers boosted 145 29 146 29:=
  checked 250 156871688084025735 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted74:Covers boosted 145 30 146 30:=
  dualCheck 271 169169990330377600 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted75:Covers boosted 145 29 146 30:=
  byIndex 29 uboosted73 uboosted74
private theorem uboosted76:Covers boosted 142 29 146 30:=
  byTotal 144 uboosted72 uboosted75
private theorem uboosted77:Covers boosted 142 31 146 31:=
  checked 251 188554704632195227 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted78:Covers boosted 142 29 146 31:=
  byIndex 30 uboosted76 uboosted77
private theorem uboosted79:Covers boosted 147 29 150 29:=
  checked 250 161023534902178059 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted80:Covers boosted 147 30 148 30:=
  dualCheck 271 171398338143288137 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted81:Covers boosted 149 30 149 30:=
  dualCheck 271 172512512049743406 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted82:Covers boosted 150 30 150 30:=
  empty_tile (by decide)
private theorem uboosted83:Covers boosted 149 30 150 30:=
  byTotal 149 uboosted81 uboosted82
private theorem uboosted84:Covers boosted 147 30 150 30:=
  byTotal 148 uboosted80 uboosted83
private theorem uboosted85:Covers boosted 147 29 150 30:=
  byIndex 29 uboosted79 uboosted84
private theorem uboosted86:Covers boosted 147 31 150 31:=
  empty_tile (by decide)
private theorem uboosted87:Covers boosted 147 29 150 31:=
  byIndex 30 uboosted85 uboosted86
private theorem uboosted88:Covers boosted 142 29 150 31:=
  byTotal 146 uboosted78 uboosted87
private theorem uboosted89:Covers boosted 133 29 150 31:=
  byTotal 141 uboosted69 uboosted88
private theorem uboosted90:Covers boosted 133 25 150 31:=
  byIndex 28 uboosted64 uboosted89
private theorem uboosted91:Covers boosted 114 25 150 31:=
  byTotal 132 uboosted59 uboosted90
private theorem uboosted92:Covers boosted 114 18 150 31:=
  byIndex 24 uboosted56 uboosted91
private theorem uboosted93:Covers boosted 76 18 150 31:=
  byTotal 113 uboosted49 uboosted92
private theorem uboosted94:Covers boosted 76 3 150 31:=
  byIndex 17 uboosted44 uboosted93
private theorem uboosted95:Covers boosted 1 3 150 31:=
  byTotal 75 uboosted29 uboosted94
private theorem uboosted96:Covers boosted 1 32 38 38:=
  checked 222 95268159951536783 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted97:Covers boosted 1 39 38 45:=
  checked 233 159360260127530002 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted98:Covers boosted 1 32 38 45:=
  byIndex 38 uboosted96 uboosted97
private theorem uboosted99:Covers boosted 39 32 75 38:=
  checked 234 160960594153059037 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted100:Covers boosted 39 39 75 45:=
  byTotal 57 (checked 242 187539037247498745 rfl (by decide) (by unfold Allows; decide)) (checked 245 235646696960826173 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted101:Covers boosted 39 32 75 45:=
  byIndex 38 uboosted99 uboosted100
private theorem uboosted102:Covers boosted 1 32 75 45:=
  byTotal 38 uboosted98 uboosted101
private theorem uboosted103:Covers boosted 1 46 38 52:=
  checked 241 220131976488068072 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted104:Covers boosted 1 53 19 59:=
  byIndex 56 (checked 247 229180637981282008 rfl (by decide) (by unfold Allows; decide)) (checked 250 263728451357841451 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted105:Covers boosted 20 53 38 56:=
  checked 249 252389183491801532 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted106:Covers boosted 20 57 38 59:=
  empty_tile (by decide)
private theorem uboosted107:Covers boosted 20 53 38 59:=
  byIndex 56 uboosted105 uboosted106
private theorem uboosted108:Covers boosted 1 53 38 59:=
  byTotal 19 uboosted104 uboosted107
private theorem uboosted109:Covers boosted 1 46 38 59:=
  byIndex 52 uboosted103 uboosted108
private theorem uboosted110:Covers boosted 39 46 57 52:=
  checked 247 243555272581775084 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted111:Covers boosted 58 46 75 49:=
  checked 250 268125361799154235 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted112:Covers boosted 58 50 75 52:=
  empty_tile (by decide)
private theorem uboosted113:Covers boosted 58 46 75 52:=
  byIndex 49 uboosted111 uboosted112
private theorem uboosted114:Covers boosted 39 46 75 52:=
  byTotal 57 uboosted110 uboosted113
private theorem uboosted115:Covers boosted 39 53 75 59:=
  empty_tile (by decide)
private theorem uboosted116:Covers boosted 39 46 75 59:=
  byIndex 52 uboosted114 uboosted115
private theorem uboosted117:Covers boosted 1 46 75 59:=
  byTotal 38 uboosted109 uboosted116
private theorem uboosted118:Covers boosted 1 32 75 59:=
  byIndex 45 uboosted102 uboosted117
private theorem uboosted119:Covers boosted 76 32 94 38:=
  checked 242 191068975403253906 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted120:Covers boosted 95 32 113 35:=
  checked 245 187765352370279092 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted121:Covers boosted 95 36 113 38:=
  dualCheck 271 200113068807621016 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted122:Covers boosted 95 32 113 38:=
  byIndex 35 uboosted120 uboosted121
private theorem uboosted123:Covers boosted 76 32 113 38:=
  byTotal 94 uboosted119 uboosted122
private theorem uboosted124:Covers boosted 76 39 85 42:=
  checked 248 225157349422836270 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted125:Covers boosted 86 39 94 40:=
  checked 249 214334889543122682 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted126:Covers boosted 86 41 94 42:=
  checked 250 244713942053857801 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted127:Covers boosted 86 39 94 42:=
  byIndex 40 uboosted125 uboosted126
private theorem uboosted128:Covers boosted 76 39 94 42:=
  byTotal 85 uboosted124 uboosted127
private theorem uboosted129:Covers boosted 76 43 85 45:=
  checked 250 257961820604642758 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted130:Covers boosted 86 43 94 45:=
  empty_tile (by decide)
private theorem uboosted131:Covers boosted 76 43 94 45:=
  byTotal 85 uboosted129 uboosted130
private theorem uboosted132:Covers boosted 76 39 94 45:=
  byIndex 42 uboosted128 uboosted131
private theorem uboosted133:Covers boosted 95 39 104 40:=
  checked 250 234376387227674331 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted134:Covers boosted 95 41 104 42:=
  empty_tile (by decide)
private theorem uboosted135:Covers boosted 95 39 104 42:=
  byIndex 40 uboosted133 uboosted134
private theorem uboosted136:Covers boosted 105 39 113 42:=
  empty_tile (by decide)
private theorem uboosted137:Covers boosted 95 39 113 42:=
  byTotal 104 uboosted135 uboosted136
private theorem uboosted138:Covers boosted 95 43 113 45:=
  empty_tile (by decide)
private theorem uboosted139:Covers boosted 95 39 113 45:=
  byIndex 42 uboosted137 uboosted138
private theorem uboosted140:Covers boosted 76 39 113 45:=
  byTotal 94 uboosted132 uboosted139
private theorem uboosted141:Covers boosted 76 32 113 45:=
  byIndex 38 uboosted123 uboosted140
private theorem uboosted142:Covers boosted 114 32 123 35:=
  dualCheck 271 181792737543690255 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted143:Covers boosted 124 32 128 33:=
  dualCheck 271 181316732721340869 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted144:Covers boosted 129 32 132 32:=
  checked 250 175726697792425129 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted145:Covers boosted 129 33 132 33:=
  dualCheck 271 186709241550937076 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted146:Covers boosted 129 32 132 33:=
  byIndex 32 uboosted144 uboosted145
private theorem uboosted147:Covers boosted 124 32 132 33:=
  byTotal 128 uboosted143 uboosted146
private theorem uboosted148:Covers boosted 124 34 132 35:=
  dualCheck 271 194415616718388056 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted149:Covers boosted 124 32 132 35:=
  byIndex 33 uboosted147 uboosted148
private theorem uboosted150:Covers boosted 114 32 132 35:=
  byTotal 123 uboosted142 uboosted149
private theorem uboosted151:Covers boosted 114 36 118 37:=
  dualCheck 271 204613699117638983 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted152:Covers boosted 114 38 118 38:=
  empty_tile (by decide)
private theorem uboosted153:Covers boosted 114 36 118 38:=
  byIndex 37 uboosted151 uboosted152
private theorem uboosted154:Covers boosted 119 36 121 36:=
  dualCheck 271 205608774317073181 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted155:Covers boosted 119 37 121 37:=
  empty_tile (by decide)
private theorem uboosted156:Covers boosted 119 36 121 37:=
  byIndex 36 uboosted154 uboosted155
private theorem uboosted157:Covers boosted 122 36 123 37:=
  empty_tile (by decide)
private theorem uboosted158:Covers boosted 119 36 123 37:=
  byTotal 121 uboosted156 uboosted157
private theorem uboosted159:Covers boosted 119 38 123 38:=
  empty_tile (by decide)
private theorem uboosted160:Covers boosted 119 36 123 38:=
  byIndex 37 uboosted158 uboosted159
private theorem uboosted161:Covers boosted 114 36 123 38:=
  byTotal 118 uboosted153 uboosted160
private theorem uboosted162:Covers boosted 124 36 132 38:=
  empty_tile (by decide)
private theorem uboosted163:Covers boosted 114 36 132 38:=
  byTotal 123 uboosted161 uboosted162
private theorem uboosted164:Covers boosted 114 32 132 38:=
  byIndex 35 uboosted150 uboosted163
private theorem uboosted165:Covers boosted 133 32 135 32:=
  checked 250 179552883018702723 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted166:Covers boosted 133 33 134 33:=
  dualCheck 271 189405495965735179 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted167:Covers boosted 135 33 135 33:=
  empty_tile (by decide)
private theorem uboosted168:Covers boosted 133 33 135 33:=
  byTotal 134 uboosted166 uboosted167
private theorem uboosted169:Covers boosted 133 32 135 33:=
  byIndex 32 uboosted165 uboosted168
private theorem uboosted170:Covers boosted 136 32 137 32:=
  checked 251 181292751388111181 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted171:Covers boosted 136 33 137 33:=
  empty_tile (by decide)
private theorem uboosted172:Covers boosted 136 32 137 33:=
  byIndex 32 uboosted170 uboosted171
private theorem uboosted173:Covers boosted 133 32 137 33:=
  byTotal 135 uboosted169 uboosted172
private theorem uboosted174:Covers boosted 138 32 141 32:=
  checked 251 186371327813657057 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted175:Covers boosted 138 33 141 33:=
  empty_tile (by decide)
private theorem uboosted176:Covers boosted 138 32 141 33:=
  byIndex 32 uboosted174 uboosted175
private theorem uboosted177:Covers boosted 133 32 141 33:=
  byTotal 137 uboosted173 uboosted176
private theorem uboosted178:Covers boosted 133 34 141 35:=
  empty_tile (by decide)
private theorem uboosted179:Covers boosted 133 32 141 35:=
  byIndex 33 uboosted177 uboosted178
private theorem uboosted180:Covers boosted 142 32 150 35:=
  empty_tile (by decide)
private theorem uboosted181:Covers boosted 133 32 150 35:=
  byTotal 141 uboosted179 uboosted180
private theorem uboosted182:Covers boosted 133 36 150 38:=
  empty_tile (by decide)
private theorem uboosted183:Covers boosted 133 32 150 38:=
  byIndex 35 uboosted181 uboosted182
private theorem uboosted184:Covers boosted 114 32 150 38:=
  byTotal 132 uboosted164 uboosted183
private theorem uboosted185:Covers boosted 114 39 150 45:=
  empty_tile (by decide)
private theorem uboosted186:Covers boosted 114 32 150 45:=
  byIndex 38 uboosted184 uboosted185
private theorem uboosted187:Covers boosted 76 32 150 45:=
  byTotal 113 uboosted141 uboosted186
private theorem uboosted188:Covers boosted 76 46 150 59:=
  empty_tile (by decide)
private theorem uboosted189:Covers boosted 76 32 150 59:=
  byIndex 45 uboosted187 uboosted188
private theorem uboosted190:Covers boosted 1 32 150 59:=
  byTotal 75 uboosted118 uboosted189
private theorem uboosted191:Covers boosted 1 3 150 59:=
  byIndex 31 uboosted95 uboosted190
private theorem uboosted192:Covers boosted 151 3 169 6:=
  checked 224 9386593355507446 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted193:Covers boosted 151 7 169 10:=
  checked 231 21963824986806120 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted194:Covers boosted 151 3 169 10:=
  byIndex 6 uboosted192 uboosted193
private theorem uboosted195:Covers boosted 170 3 188 6:=
  checked 230 10135109657826125 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted196:Covers boosted 170 7 188 10:=
  checked 236 23838398423491684 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted197:Covers boosted 170 3 188 10:=
  byIndex 6 uboosted195 uboosted196
private theorem uboosted198:Covers boosted 151 3 188 10:=
  byTotal 169 uboosted194 uboosted197
private theorem uboosted199:Covers boosted 151 11 188 17:=
  byTotal 169 (checked 236 60831639659690353 rfl (by decide) (by unfold Allows; decide)) (checked 240 66311747679947247 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted200:Covers boosted 151 3 188 17:=
  byIndex 10 uboosted198 uboosted199
private theorem uboosted201:Covers boosted 189 3 207 6:=
  checked 235 10891237893549664 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted202:Covers boosted 189 7 207 10:=
  checked 240 25743130075961210 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted203:Covers boosted 189 3 207 10:=
  byIndex 6 uboosted201 uboosted202
private theorem uboosted204:Covers boosted 208 3 225 6:=
  checked 240 11559639220741857 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted205:Covers boosted 208 7 225 10:=
  checked 243 27581634728664164 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted206:Covers boosted 208 3 225 10:=
  byIndex 6 uboosted204 uboosted205
private theorem uboosted207:Covers boosted 189 3 225 10:=
  byTotal 207 uboosted203 uboosted206
private theorem uboosted208:Covers boosted 189 11 207 14:=
  checked 243 46819994916626725 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted209:Covers boosted 189 15 207 17:=
  checked 247 70608564926124873 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted210:Covers boosted 189 11 207 17:=
  byIndex 14 uboosted208 uboosted209
private theorem uboosted211:Covers boosted 208 11 225 14:=
  checked 246 50158627221440967 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted212:Covers boosted 208 15 225 17:=
  checked 249 75981849228307829 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted213:Covers boosted 208 11 225 17:=
  byIndex 14 uboosted211 uboosted212
private theorem uboosted214:Covers boosted 189 11 225 17:=
  byTotal 207 uboosted210 uboosted213
private theorem uboosted215:Covers boosted 189 3 225 17:=
  byIndex 10 uboosted207 uboosted214
private theorem uboosted216:Covers boosted 151 3 225 17:=
  byTotal 188 uboosted200 uboosted215
private theorem uboosted217:Covers boosted 151 18 169 21:=
  checked 243 106720380169526119 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted218:Covers boosted 151 22 169 24:=
  byTotal 160 (checked 246 130825056420648374 rfl (by decide) (by unfold Allows; decide)) (byTotal 165 (checked 248 133586590916392647 rfl (by decide) (by unfold Allows; decide)) (byIndex 23 (checked 248 110981896779421787 rfl (by decide) (by unfold Allows; decide)) (checked 250 135514305645014333 rfl (by decide) (by unfold Allows; decide))))
private theorem uboosted219:Covers boosted 151 18 169 24:=
  byIndex 21 uboosted217 uboosted218
private theorem uboosted220:Covers boosted 170 18 179 21:=
  byIndex 19 (checked 246 84565011118562537 rfl (by decide) (by unfold Allows; decide)) (checked 247 110850424601877807 rfl (by decide) (by unfold Allows; decide))
private theorem uboosted221:Covers boosted 180 18 188 19:=
  checked 247 88340403380243623 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted222:Covers boosted 180 20 188 21:=
  checked 249 115261101100641665 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted223:Covers boosted 180 18 188 21:=
  byIndex 19 uboosted221 uboosted222
private theorem uboosted224:Covers boosted 170 18 188 21:=
  byTotal 179 uboosted220 uboosted223
private theorem uboosted225:Covers boosted 170 22 174 23:=
  checked 249 113677862260602672 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted226:Covers boosted 170 24 174 24:=
  checked 250 139422338459176791 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted227:Covers boosted 170 22 174 24:=
  byIndex 23 uboosted225 uboosted226
private theorem uboosted228:Covers boosted 175 22 179 23:=
  checked 249 116874123425009996 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted229:Covers boosted 175 24 179 24:=
  checked 251 142688919580415487 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted230:Covers boosted 175 22 179 24:=
  byIndex 23 uboosted228 uboosted229
private theorem uboosted231:Covers boosted 170 22 179 24:=
  byTotal 174 uboosted227 uboosted230
private theorem uboosted232:Covers boosted 180 22 184 23:=
  checked 250 119530757835073849 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted233:Covers boosted 180 24 184 24:=
  empty_tile (by decide)
private theorem uboosted234:Covers boosted 180 22 184 24:=
  byIndex 23 uboosted232 uboosted233
private theorem uboosted235:Covers boosted 185 22 188 23:=
  checked 251 121529448043216299 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted236:Covers boosted 185 24 188 24:=
  empty_tile (by decide)
private theorem uboosted237:Covers boosted 185 22 188 24:=
  byIndex 23 uboosted235 uboosted236
private theorem uboosted238:Covers boosted 180 22 188 24:=
  byTotal 184 uboosted234 uboosted237
private theorem uboosted239:Covers boosted 170 22 188 24:=
  byTotal 179 uboosted231 uboosted238
private theorem uboosted240:Covers boosted 170 18 188 24:=
  byIndex 21 uboosted224 uboosted239
private theorem uboosted241:Covers boosted 151 18 188 24:=
  byTotal 169 uboosted219 uboosted240
private theorem uboosted242:Covers boosted 151 25 160 26:=
  checked 248 136920151512750323 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted243:Covers boosted 151 27 160 28:=
  dualCheck 271 152799876066340146 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted244:Covers boosted 151 25 160 28:=
  byIndex 26 uboosted242 uboosted243
private theorem uboosted245:Covers boosted 161 25 169 26:=
  checked 250 143116888493521665 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted246:Covers boosted 161 27 163 27:=
  dualCheck 271 151777069396579154 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted247:Covers boosted 161 28 163 28:=
  empty_tile (by decide)
private theorem uboosted248:Covers boosted 161 27 163 28:=
  byIndex 27 uboosted246 uboosted247
private theorem uboosted249:Covers boosted 164 27 165 27:=
  dualCheck 271 153582073129355784 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted250:Covers boosted 164 28 165 28:=
  empty_tile (by decide)
private theorem uboosted251:Covers boosted 164 27 165 28:=
  byIndex 27 uboosted249 uboosted250
private theorem uboosted252:Covers boosted 161 27 165 28:=
  byTotal 163 uboosted248 uboosted251
private theorem uboosted253:Covers boosted 166 27 169 28:=
  empty_tile (by decide)
private theorem uboosted254:Covers boosted 161 27 169 28:=
  byTotal 165 uboosted252 uboosted253
private theorem uboosted255:Covers boosted 161 25 169 28:=
  byIndex 26 uboosted245 uboosted254
private theorem uboosted256:Covers boosted 151 25 169 28:=
  byTotal 160 uboosted244 uboosted255
private theorem uboosted257:Covers boosted 151 29 153 29:=
  checked 251 163404828547412090 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted258:Covers boosted 151 30 153 30:=
  empty_tile (by decide)
private theorem uboosted259:Covers boosted 151 29 153 30:=
  byIndex 29 uboosted257 uboosted258
private theorem uboosted260:Covers boosted 154 29 155 29:=
  checked 251 165471391747975506 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted261:Covers boosted 154 30 155 30:=
  empty_tile (by decide)
private theorem uboosted262:Covers boosted 154 29 155 30:=
  byIndex 29 uboosted260 uboosted261
private theorem uboosted263:Covers boosted 151 29 155 30:=
  byTotal 153 uboosted259 uboosted262
private theorem uboosted264:Covers boosted 151 31 155 31:=
  empty_tile (by decide)
private theorem uboosted265:Covers boosted 151 29 155 31:=
  byIndex 30 uboosted263 uboosted264
private theorem uboosted266:Covers boosted 156 29 160 31:=
  empty_tile (by decide)
private theorem uboosted267:Covers boosted 151 29 160 31:=
  byTotal 155 uboosted265 uboosted266
private theorem uboosted268:Covers boosted 161 29 169 31:=
  empty_tile (by decide)
private theorem uboosted269:Covers boosted 151 29 169 31:=
  byTotal 160 uboosted267 uboosted268
private theorem uboosted270:Covers boosted 151 25 169 31:=
  byIndex 28 uboosted256 uboosted269
private theorem uboosted271:Covers boosted 170 25 179 26:=
  checked 251 150689240196238787 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted272:Covers boosted 170 27 179 28:=
  empty_tile (by decide)
private theorem uboosted273:Covers boosted 170 25 179 28:=
  byIndex 26 uboosted271 uboosted272
private theorem uboosted274:Covers boosted 180 25 188 28:=
  empty_tile (by decide)
private theorem uboosted275:Covers boosted 170 25 188 28:=
  byTotal 179 uboosted273 uboosted274
private theorem uboosted276:Covers boosted 170 29 188 31:=
  empty_tile (by decide)
private theorem uboosted277:Covers boosted 170 25 188 31:=
  byIndex 28 uboosted275 uboosted276
private theorem uboosted278:Covers boosted 151 25 188 31:=
  byTotal 169 uboosted270 uboosted277
private theorem uboosted279:Covers boosted 151 18 188 31:=
  byIndex 24 uboosted241 uboosted278
private theorem uboosted280:Covers boosted 189 18 198 19:=
  checked 249 92123134528596181 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted281:Covers boosted 189 20 198 21:=
  checked 250 120727223419447236 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted282:Covers boosted 189 18 198 21:=
  byIndex 19 uboosted280 uboosted281
private theorem uboosted283:Covers boosted 199 18 207 19:=
  checked 250 95812047958111752 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted284:Covers boosted 199 20 203 21:=
  byTotal 201 (checked 251 121973337834243842 rfl (by decide) (by unfold Allows; decide)) (empty_tile (by decide))
private theorem uboosted285:Covers boosted 204 20 207 21:=
  empty_tile (by decide)
private theorem uboosted286:Covers boosted 199 20 207 21:=
  byTotal 203 uboosted284 uboosted285
private theorem uboosted287:Covers boosted 199 18 207 21:=
  byIndex 19 uboosted283 uboosted286
private theorem uboosted288:Covers boosted 189 18 207 21:=
  byTotal 198 uboosted282 uboosted287
private theorem uboosted289:Covers boosted 189 22 193 23:=
  checked 251 124696904460493623 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted290:Covers boosted 189 24 193 24:=
  empty_tile (by decide)
private theorem uboosted291:Covers boosted 189 22 193 24:=
  byIndex 23 uboosted289 uboosted290
private theorem uboosted292:Covers boosted 194 22 198 24:=
  empty_tile (by decide)
private theorem uboosted293:Covers boosted 189 22 198 24:=
  byTotal 193 uboosted291 uboosted292
private theorem uboosted294:Covers boosted 199 22 207 24:=
  empty_tile (by decide)
private theorem uboosted295:Covers boosted 189 22 207 24:=
  byTotal 198 uboosted293 uboosted294
private theorem uboosted296:Covers boosted 189 18 207 24:=
  byIndex 21 uboosted288 uboosted295
private theorem uboosted297:Covers boosted 208 18 216 19:=
  checked 251 99467305398864006 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted298:Covers boosted 208 20 216 21:=
  empty_tile (by decide)
private theorem uboosted299:Covers boosted 208 18 216 21:=
  byIndex 19 uboosted297 uboosted298
private theorem uboosted300:Covers boosted 217 18 225 21:=
  empty_tile (by decide)
private theorem uboosted301:Covers boosted 208 18 225 21:=
  byTotal 216 uboosted299 uboosted300
private theorem uboosted302:Covers boosted 208 22 225 24:=
  empty_tile (by decide)
private theorem uboosted303:Covers boosted 208 18 225 24:=
  byIndex 21 uboosted301 uboosted302
private theorem uboosted304:Covers boosted 189 18 225 24:=
  byTotal 207 uboosted296 uboosted303
private theorem uboosted305:Covers boosted 189 25 225 31:=
  empty_tile (by decide)
private theorem uboosted306:Covers boosted 189 18 225 31:=
  byIndex 24 uboosted304 uboosted305
private theorem uboosted307:Covers boosted 151 18 225 31:=
  byTotal 188 uboosted279 uboosted306
private theorem uboosted308:Covers boosted 151 3 225 31:=
  byIndex 17 uboosted216 uboosted307
private theorem uboosted309:Covers boosted 226 3 244 6:=
  checked 243 12359762250759079 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted310:Covers boosted 226 7 244 10:=
  checked 246 29488902125239055 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted311:Covers boosted 226 3 244 10:=
  byIndex 6 uboosted309 uboosted310
private theorem uboosted312:Covers boosted 245 3 262 6:=
  checked 246 13087605075221998 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted313:Covers boosted 245 7 262 10:=
  checked 249 31224613315197167 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted314:Covers boosted 245 3 262 10:=
  byIndex 6 uboosted312 uboosted313
private theorem uboosted315:Covers boosted 226 3 262 10:=
  byTotal 244 uboosted311 uboosted314
private theorem uboosted316:Covers boosted 226 11 244 14:=
  checked 249 53622777511737786 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted317:Covers boosted 226 15 244 17:=
  empty_tile (by decide)
private theorem uboosted318:Covers boosted 226 11 244 17:=
  byIndex 14 uboosted316 uboosted317
private theorem uboosted319:Covers boosted 245 11 262 17:=
  empty_tile (by decide)
private theorem uboosted320:Covers boosted 226 11 262 17:=
  byTotal 244 uboosted318 uboosted319
private theorem uboosted321:Covers boosted 226 3 262 17:=
  byIndex 10 uboosted315 uboosted320
private theorem uboosted322:Covers boosted 263 3 281 6:=
  checked 249 13844374206276882 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted323:Covers boosted 263 7 281 10:=
  checked 251 33178159757126676 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted324:Covers boosted 263 3 281 10:=
  byIndex 6 uboosted322 uboosted323
private theorem uboosted325:Covers boosted 282 3 299 6:=
  checked 251 14597179249582074 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted326:Covers boosted 282 7 299 10:=
  empty_tile (by decide)
private theorem uboosted327:Covers boosted 282 3 299 10:=
  byIndex 6 uboosted325 uboosted326
private theorem uboosted328:Covers boosted 263 3 299 10:=
  byTotal 281 uboosted324 uboosted327
private theorem uboosted329:Covers boosted 263 11 299 17:=
  empty_tile (by decide)
private theorem uboosted330:Covers boosted 263 3 299 17:=
  byIndex 10 uboosted328 uboosted329
private theorem uboosted331:Covers boosted 226 3 299 17:=
  byTotal 262 uboosted321 uboosted330
private theorem uboosted332:Covers boosted 226 18 299 31:=
  empty_tile (by decide)
private theorem uboosted333:Covers boosted 226 3 299 31:=
  byIndex 17 uboosted331 uboosted332
private theorem uboosted334:Covers boosted 151 3 299 31:=
  byTotal 225 uboosted308 uboosted333
private theorem uboosted335:Covers boosted 151 32 299 59:=
  empty_tile (by decide)
private theorem uboosted336:Covers boosted 151 3 299 59:=
  byIndex 31 uboosted334 uboosted335
private theorem uboosted337:Covers boosted 1 3 299 59:=
  byTotal 150 uboosted191 uboosted336
private theorem lboosted1:LowCovers boosted 1 2 75 30:=
  checkedLow 6029476037126430 rfl (by unfold Allows; decide)
private theorem lboosted2:LowCovers boosted 76 2 150 16:=
  checkedLow 3730216444080622 rfl (by unfold Allows; decide)
private theorem lboosted3:LowCovers boosted 76 17 150 30:=
  checkedLow 13498313082081855 rfl (by unfold Allows; decide)
private theorem lboosted4:LowCovers boosted 76 2 150 30:=
  lowIndex 16 lboosted2 lboosted3
private theorem lboosted5:LowCovers boosted 1 2 150 30:=
  lowTotal 75 lboosted1 lboosted4
private theorem lboosted6:LowCovers boosted 1 31 150 59:=
  checkedLow 48665906609567598 rfl (by unfold Allows; decide)
private theorem lboosted7:LowCovers boosted 1 2 150 59:=
  lowIndex 30 lboosted5 lboosted6
private theorem lboosted8:LowCovers boosted 151 2 225 16:=
  checkedLow 5692738310998597 rfl (by unfold Allows; decide)
private theorem lboosted9:LowCovers boosted 151 17 225 30:=
  checkedLow 20967150127037280 rfl (by unfold Allows; decide)
private theorem lboosted10:LowCovers boosted 151 2 225 30:=
  lowIndex 16 lboosted8 lboosted9
private theorem lboosted11:LowCovers boosted 226 2 299 16:=
  checkedLow 7629093219690999 rfl (by unfold Allows; decide)
private theorem lboosted12:LowCovers boosted 226 17 299 30:=
  lowEmpty (by decide)
private theorem lboosted13:LowCovers boosted 226 2 299 30:=
  lowIndex 16 lboosted11 lboosted12
private theorem lboosted14:LowCovers boosted 151 2 299 30:=
  lowTotal 225 lboosted10 lboosted13
private theorem lboosted15:LowCovers boosted 151 31 299 59:=
  lowEmpty (by decide)
private theorem lboosted16:LowCovers boosted 151 2 299 59:=
  lowIndex 30 lboosted14 lboosted15
private theorem lboosted17:LowCovers boosted 1 2 299 59:=
  lowTotal 150 lboosted7 lboosted16
theorem boosted_cert:Certified boosted ∧ LowCertified boosted:=
  ⟨uboosted337,lboosted17⟩


end
end Koala6979.Proof08
