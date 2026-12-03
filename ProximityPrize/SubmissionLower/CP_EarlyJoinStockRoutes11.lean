import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes10
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows19_e591767b2c4f911f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinSharedGradeInvoice13
section Z6969Source1270
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice13
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 29) : Done (12 : Fin 18) r := by
  apply small r 29 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (12 : Fin 18) = 13 from rfl]
  exact EarlyJoinExtendedBills.bill13
end Research6969.EarlyJoinSharedGradeInvoice13
end Z6969Source1270

-- Source: Research6969.EarlyJoinHighDispatch13Band0
section Z6969Source1271
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (12 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice13.counted _ (by decide : 22 ≤ 29)
end Research6969.EarlyJoinHighDispatch13Band0
end Z6969Source1271

-- Source: Research6969.EarlyJoinHighDispatch13Band1
section Z6969Source1272
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (12 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice13.counted _ (by decide : 24 ≤ 29)
end Research6969.EarlyJoinHighDispatch13Band1
end Z6969Source1272

-- Source: Research6969.EarlyJoinHighDispatch13Band2
section Z6969Source1273
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band2
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (12 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinSharedGradeInvoice13.counted _ (by decide : 27 ≤ 29)
end Research6969.EarlyJoinHighDispatch13Band2
end Z6969Source1273

-- Source: Research6969.EarlyJoinHighDispatch13Band3
section Z6969Source1276
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (12:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1907 checked1907) <|
      join (entire cell1908 checked1908) <|
      entire cell1909 checked1909
  · exact
      join (entire cell1910 checked1910) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (entire cell1911 checked1911) <|
      join (entire cell1912 checked1912) <|
      join (entire cell1913 checked1913) <|
      entire cell1914 checked1914
  · exact
      join (entire cell1915 checked1915) <|
      join (entire cell1916 checked1916) <|
      join (entire cell1917 checked1917) <|
      join (entire cell1918 checked1918) <|
      join (entire cell1919 checked1919) <|
      join (entire cell1920 checked1920) <|
      entire cell1921 checked1921
  · exact
      join (entire cell1922 checked1922) <|
      join (entire cell1923 checked1923) <|
      join (entire cell1924 checked1924) <|
      join (entire cell1925 checked1925) <|
      entire cell1926 checked1926
end Research6969.EarlyJoinHighDispatch13Band3
end Z6969Source1276

-- Source: Research6969.EarlyJoinHighDispatch13Band4
section Z6969Source1277
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (12:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1927 checked1927) <|
      entire cell1928 checked1928
  · exact
      join (entire cell1929 checked1929) <|
      join (needed ⟨3,by decide⟩) <|
      join (needed ⟨4,by decide⟩) <|
      join (needed ⟨5,by decide⟩) <|
      join (entire cell1930 checked1930) <|
      join (entire cell1931 checked1931) <|
      join (entire cell1932 checked1932) <|
      join (entire cell1933 checked1933) <|
      entire cell1934 checked1934
  · exact
      join (entire cell1935 checked1935) <|
      join (entire cell1936 checked1936) <|
      join (entire cell1937 checked1937) <|
      join (entire cell1938 checked1938) <|
      join (entire cell1939 checked1939) <|
      join (entire cell1940 checked1940) <|
      join (entire cell1941 checked1941) <|
      entire cell1942 checked1942
  · exact
      join (entire cell1943 checked1943) <|
      join (entire cell1944 checked1944) <|
      join (entire cell1945 checked1945) <|
      join (entire cell1946 checked1946) <|
      entire cell1947 checked1947
end Research6969.EarlyJoinHighDispatch13Band4
end Z6969Source1277

-- Source: Research6969.EarlyJoinHighDispatch13Band5
section Z6969Source1279
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (12:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1948 checked1948) <|
      entire cell1949 checked1949
  · exact
      join (entire cell1950 checked1950) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (entire cell1951 checked1951) <|
      join (entire cell1952 checked1952) <|
      join (entire cell1953 checked1953) <|
      join (entire cell1954 checked1954) <|
      entire cell1955 checked1955
  · exact
      join (entire cell1956 checked1956) <|
      join (entire cell1957 checked1957) <|
      join (entire cell1958 checked1958) <|
      join (entire cell1959 checked1959) <|
      join (entire cell1960 checked1960) <|
      join (entire cell1961 checked1961) <|
      join (entire cell1962 checked1962) <|
      entire cell1963 checked1963
end Research6969.EarlyJoinHighDispatch13Band5
end Z6969Source1279

-- Source: Research6969.EarlyJoinHighDispatch13Band6
section Z6969Source1280
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (12:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1965 EarlyJoinWholeRows.checked1965
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (12:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1964 EarlyJoinWholeRows.checked1964
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (12:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1971 EarlyJoinWholeRows.checked1971
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49:Done (12:Fin 18) ⟨50,63,10,2,49,some 64⟩:=entire EarlyJoinWholeRows.cell1970 EarlyJoinWholeRows.checked1970
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 49:=join (leaf2_49) (tail2_65 needed)
private theorem leaf2_41:Done (12:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinWholeRows.cell1969 EarlyJoinWholeRows.checked1969
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_29:Done (12:Fin 18) ⟨50,63,10,2,29,some 40⟩:=entire EarlyJoinWholeRows.cell1968 EarlyJoinWholeRows.checked1968
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25:Done (12:Fin 18) ⟨50,63,10,2,25,some 28⟩:=entire EarlyJoinWholeRows.cell1967 EarlyJoinWholeRows.checked1967
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 25:=join (leaf2_25) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨11,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨10,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨9,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (12:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinWholeRows.cell1966 EarlyJoinWholeRows.checked1966
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (12:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinWholeRows.cell1979 EarlyJoinWholeRows.checked1979
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (12:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinWholeRows.cell1978 EarlyJoinWholeRows.checked1978
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (12:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (12:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinWholeRows.cell1977 EarlyJoinWholeRows.checked1977
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_29:Done (12:Fin 18) ⟨50,63,10,3,29,some 40⟩:=entire EarlyJoinWholeRows.cell1976 EarlyJoinWholeRows.checked1976
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_41 needed)
private theorem leaf3_21:Done (12:Fin 18) ⟨50,63,10,3,21,some 28⟩:=entire EarlyJoinWholeRows.cell1975 EarlyJoinWholeRows.checked1975
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_29 needed)
private theorem leaf3_13:Done (12:Fin 18) ⟨50,63,10,3,13,some 20⟩:=entire EarlyJoinWholeRows.cell1974 EarlyJoinWholeRows.checked1974
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_21 needed)
private theorem leaf3_4:Done (12:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinWholeRows.cell1973 EarlyJoinWholeRows.checked1973
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (12:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1972 EarlyJoinWholeRows.checked1972
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (12:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch13Band6
end Z6969Source1280

-- Source: Research6969.EarlyJoinHighDispatch13Band7
section Z6969Source1282
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch13Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (12:Fin 18) 64 591 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1980 checked1980) <|
      entire cell1981 checked1981
  · exact
      join (entire cell1982 checked1982) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (needed ⟨16,by decide⟩) <|
      join (needed ⟨17,by decide⟩) <|
      join (entire cell1983 checked1983) <|
      join (needed ⟨18,by decide⟩) <|
      entire cell1984 checked1984
end Research6969.EarlyJoinHighDispatch13Band7
end Z6969Source1282

-- Source: Research6969.EarlyJoinHighDispatchSeed13
section Z6969Source1283
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed13
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed13.Required) (s:State (12:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (12:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 12+savedRescueGrade 12) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch13Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch13Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed13
end Z6969Source1283

-- Source: Research6969.EarlyJoinHighPendingSeed14
section Z6969Source1284
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed14
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨64,628,12,2,13,some 16⟩,⟨64,628,12,2,17,some 20⟩,⟨64,628,12,2,21,some 24⟩,⟨64,628,12,2,25,some 28⟩,⟨64,628,12,2,29,some 32⟩,⟨64,628,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (13:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed14
end Z6969Source1284

-- Source: Research6969.EarlyJoinSharedGradeInvoice14
section Z6969Source1285
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice14
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 30) : Done (13 : Fin 18) r := by
  apply small r 30 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (13 : Fin 18) = 14 from rfl]
  exact EarlyJoinExtendedBills.bill14
end Research6969.EarlyJoinSharedGradeInvoice14
end Z6969Source1285
