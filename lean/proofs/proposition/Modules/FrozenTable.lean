import CsvJoin
import FrozenCsvBlock0
import FrozenCsvBlock1
import FrozenCsvBlock2
import FrozenCsvBlock3
import FrozenCsvBlock4
import FrozenCsvBlock5
import FrozenCsvBlock6
import FrozenCsvBlock7
import FrozenCsvBlock8
import FrozenCsvBlock9

def frozenCsvChunksLLLLLR : List String := [frozenCsv1] ++ [frozenCsv2]
theorem frozenCsvChunksLLLLLR_verified : ",".intercalate frozenCsvChunksLLLLLR = csvRepr (packedValuesFrom 100 200) := by
  exact joinCheckedCsv (a := [frozenCsv1]) (b := [frozenCsv2]) (start := 100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv1_verified frozenCsv2_verified

def frozenCsvChunksLLLLL : List String := [frozenCsv0] ++ frozenCsvChunksLLLLLR
theorem frozenCsvChunksLLLLL_verified : ",".intercalate frozenCsvChunksLLLLL = csvRepr (packedValuesFrom 0 300) := by
  exact joinCheckedCsv (a := [frozenCsv0]) (b := frozenCsvChunksLLLLLR) (start := 0) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv0_verified frozenCsvChunksLLLLLR_verified

def frozenCsvChunksLLLLRR : List String := [frozenCsv4] ++ [frozenCsv5]
theorem frozenCsvChunksLLLLRR_verified : ",".intercalate frozenCsvChunksLLLLRR = csvRepr (packedValuesFrom 400 200) := by
  exact joinCheckedCsv (a := [frozenCsv4]) (b := [frozenCsv5]) (start := 400) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv4_verified frozenCsv5_verified

def frozenCsvChunksLLLLR : List String := [frozenCsv3] ++ frozenCsvChunksLLLLRR
theorem frozenCsvChunksLLLLR_verified : ",".intercalate frozenCsvChunksLLLLR = csvRepr (packedValuesFrom 300 300) := by
  exact joinCheckedCsv (a := [frozenCsv3]) (b := frozenCsvChunksLLLLRR) (start := 300) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv3_verified frozenCsvChunksLLLLRR_verified

def frozenCsvChunksLLLL : List String := frozenCsvChunksLLLLL ++ frozenCsvChunksLLLLR
theorem frozenCsvChunksLLLL_verified : ",".intercalate frozenCsvChunksLLLL = csvRepr (packedValuesFrom 0 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLLLL) (b := frozenCsvChunksLLLLR) (start := 0) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLLLL_verified frozenCsvChunksLLLLR_verified

def frozenCsvChunksLLLRLR : List String := [frozenCsv7] ++ [frozenCsv8]
theorem frozenCsvChunksLLLRLR_verified : ",".intercalate frozenCsvChunksLLLRLR = csvRepr (packedValuesFrom 700 200) := by
  exact joinCheckedCsv (a := [frozenCsv7]) (b := [frozenCsv8]) (start := 700) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv7_verified frozenCsv8_verified

def frozenCsvChunksLLLRL : List String := [frozenCsv6] ++ frozenCsvChunksLLLRLR
theorem frozenCsvChunksLLLRL_verified : ",".intercalate frozenCsvChunksLLLRL = csvRepr (packedValuesFrom 600 300) := by
  exact joinCheckedCsv (a := [frozenCsv6]) (b := frozenCsvChunksLLLRLR) (start := 600) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv6_verified frozenCsvChunksLLLRLR_verified

def frozenCsvChunksLLLRRR : List String := [frozenCsv10] ++ [frozenCsv11]
theorem frozenCsvChunksLLLRRR_verified : ",".intercalate frozenCsvChunksLLLRRR = csvRepr (packedValuesFrom 1000 200) := by
  exact joinCheckedCsv (a := [frozenCsv10]) (b := [frozenCsv11]) (start := 1000) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv10_verified frozenCsv11_verified

def frozenCsvChunksLLLRR : List String := [frozenCsv9] ++ frozenCsvChunksLLLRRR
theorem frozenCsvChunksLLLRR_verified : ",".intercalate frozenCsvChunksLLLRR = csvRepr (packedValuesFrom 900 300) := by
  exact joinCheckedCsv (a := [frozenCsv9]) (b := frozenCsvChunksLLLRRR) (start := 900) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv9_verified frozenCsvChunksLLLRRR_verified

def frozenCsvChunksLLLR : List String := frozenCsvChunksLLLRL ++ frozenCsvChunksLLLRR
theorem frozenCsvChunksLLLR_verified : ",".intercalate frozenCsvChunksLLLR = csvRepr (packedValuesFrom 600 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLLRL) (b := frozenCsvChunksLLLRR) (start := 600) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLLRL_verified frozenCsvChunksLLLRR_verified

def frozenCsvChunksLLL : List String := frozenCsvChunksLLLL ++ frozenCsvChunksLLLR
theorem frozenCsvChunksLLL_verified : ",".intercalate frozenCsvChunksLLL = csvRepr (packedValuesFrom 0 1200) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLLL) (b := frozenCsvChunksLLLR) (start := 0) (m := 600) (n := 600)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLLL_verified frozenCsvChunksLLLR_verified

def frozenCsvChunksLLRLLR : List String := [frozenCsv13] ++ [frozenCsv14]
theorem frozenCsvChunksLLRLLR_verified : ",".intercalate frozenCsvChunksLLRLLR = csvRepr (packedValuesFrom 1300 200) := by
  exact joinCheckedCsv (a := [frozenCsv13]) (b := [frozenCsv14]) (start := 1300) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv13_verified frozenCsv14_verified

def frozenCsvChunksLLRLL : List String := [frozenCsv12] ++ frozenCsvChunksLLRLLR
theorem frozenCsvChunksLLRLL_verified : ",".intercalate frozenCsvChunksLLRLL = csvRepr (packedValuesFrom 1200 300) := by
  exact joinCheckedCsv (a := [frozenCsv12]) (b := frozenCsvChunksLLRLLR) (start := 1200) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv12_verified frozenCsvChunksLLRLLR_verified

def frozenCsvChunksLLRLRR : List String := [frozenCsv16] ++ [frozenCsv17]
theorem frozenCsvChunksLLRLRR_verified : ",".intercalate frozenCsvChunksLLRLRR = csvRepr (packedValuesFrom 1600 200) := by
  exact joinCheckedCsv (a := [frozenCsv16]) (b := [frozenCsv17]) (start := 1600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv16_verified frozenCsv17_verified

def frozenCsvChunksLLRLR : List String := [frozenCsv15] ++ frozenCsvChunksLLRLRR
theorem frozenCsvChunksLLRLR_verified : ",".intercalate frozenCsvChunksLLRLR = csvRepr (packedValuesFrom 1500 300) := by
  exact joinCheckedCsv (a := [frozenCsv15]) (b := frozenCsvChunksLLRLRR) (start := 1500) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv15_verified frozenCsvChunksLLRLRR_verified

def frozenCsvChunksLLRL : List String := frozenCsvChunksLLRLL ++ frozenCsvChunksLLRLR
theorem frozenCsvChunksLLRL_verified : ",".intercalate frozenCsvChunksLLRL = csvRepr (packedValuesFrom 1200 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLRLL) (b := frozenCsvChunksLLRLR) (start := 1200) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLRLL_verified frozenCsvChunksLLRLR_verified

def frozenCsvChunksLLRRLR : List String := [frozenCsv19] ++ [frozenCsv20]
theorem frozenCsvChunksLLRRLR_verified : ",".intercalate frozenCsvChunksLLRRLR = csvRepr (packedValuesFrom 1900 200) := by
  exact joinCheckedCsv (a := [frozenCsv19]) (b := [frozenCsv20]) (start := 1900) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv19_verified frozenCsv20_verified

def frozenCsvChunksLLRRL : List String := [frozenCsv18] ++ frozenCsvChunksLLRRLR
theorem frozenCsvChunksLLRRL_verified : ",".intercalate frozenCsvChunksLLRRL = csvRepr (packedValuesFrom 1800 300) := by
  exact joinCheckedCsv (a := [frozenCsv18]) (b := frozenCsvChunksLLRRLR) (start := 1800) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv18_verified frozenCsvChunksLLRRLR_verified

def frozenCsvChunksLLRRRL : List String := [frozenCsv21] ++ [frozenCsv22]
theorem frozenCsvChunksLLRRRL_verified : ",".intercalate frozenCsvChunksLLRRRL = csvRepr (packedValuesFrom 2100 200) := by
  exact joinCheckedCsv (a := [frozenCsv21]) (b := [frozenCsv22]) (start := 2100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv21_verified frozenCsv22_verified

def frozenCsvChunksLLRRRR : List String := [frozenCsv23] ++ [frozenCsv24]
theorem frozenCsvChunksLLRRRR_verified : ",".intercalate frozenCsvChunksLLRRRR = csvRepr (packedValuesFrom 2300 200) := by
  exact joinCheckedCsv (a := [frozenCsv23]) (b := [frozenCsv24]) (start := 2300) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv23_verified frozenCsv24_verified

def frozenCsvChunksLLRRR : List String := frozenCsvChunksLLRRRL ++ frozenCsvChunksLLRRRR
theorem frozenCsvChunksLLRRR_verified : ",".intercalate frozenCsvChunksLLRRR = csvRepr (packedValuesFrom 2100 400) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLRRRL) (b := frozenCsvChunksLLRRRR) (start := 2100) (m := 200) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLRRRL_verified frozenCsvChunksLLRRRR_verified

def frozenCsvChunksLLRR : List String := frozenCsvChunksLLRRL ++ frozenCsvChunksLLRRR
theorem frozenCsvChunksLLRR_verified : ",".intercalate frozenCsvChunksLLRR = csvRepr (packedValuesFrom 1800 700) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLRRL) (b := frozenCsvChunksLLRRR) (start := 1800) (m := 300) (n := 400)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLRRL_verified frozenCsvChunksLLRRR_verified

def frozenCsvChunksLLR : List String := frozenCsvChunksLLRL ++ frozenCsvChunksLLRR
theorem frozenCsvChunksLLR_verified : ",".intercalate frozenCsvChunksLLR = csvRepr (packedValuesFrom 1200 1300) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLRL) (b := frozenCsvChunksLLRR) (start := 1200) (m := 600) (n := 700)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLRL_verified frozenCsvChunksLLRR_verified

def frozenCsvChunksLL : List String := frozenCsvChunksLLL ++ frozenCsvChunksLLR
theorem frozenCsvChunksLL_verified : ",".intercalate frozenCsvChunksLL = csvRepr (packedValuesFrom 0 2500) := by
  exact joinCheckedCsv (a := frozenCsvChunksLLL) (b := frozenCsvChunksLLR) (start := 0) (m := 1200) (n := 1300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLLL_verified frozenCsvChunksLLR_verified

def frozenCsvChunksLRLLLR : List String := [frozenCsv26] ++ [frozenCsv27]
theorem frozenCsvChunksLRLLLR_verified : ",".intercalate frozenCsvChunksLRLLLR = csvRepr (packedValuesFrom 2600 200) := by
  exact joinCheckedCsv (a := [frozenCsv26]) (b := [frozenCsv27]) (start := 2600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv26_verified frozenCsv27_verified

def frozenCsvChunksLRLLL : List String := [frozenCsv25] ++ frozenCsvChunksLRLLLR
theorem frozenCsvChunksLRLLL_verified : ",".intercalate frozenCsvChunksLRLLL = csvRepr (packedValuesFrom 2500 300) := by
  exact joinCheckedCsv (a := [frozenCsv25]) (b := frozenCsvChunksLRLLLR) (start := 2500) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv25_verified frozenCsvChunksLRLLLR_verified

def frozenCsvChunksLRLLRR : List String := [frozenCsv29] ++ [frozenCsv30]
theorem frozenCsvChunksLRLLRR_verified : ",".intercalate frozenCsvChunksLRLLRR = csvRepr (packedValuesFrom 2900 200) := by
  exact joinCheckedCsv (a := [frozenCsv29]) (b := [frozenCsv30]) (start := 2900) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv29_verified frozenCsv30_verified

def frozenCsvChunksLRLLR : List String := [frozenCsv28] ++ frozenCsvChunksLRLLRR
theorem frozenCsvChunksLRLLR_verified : ",".intercalate frozenCsvChunksLRLLR = csvRepr (packedValuesFrom 2800 300) := by
  exact joinCheckedCsv (a := [frozenCsv28]) (b := frozenCsvChunksLRLLRR) (start := 2800) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv28_verified frozenCsvChunksLRLLRR_verified

def frozenCsvChunksLRLL : List String := frozenCsvChunksLRLLL ++ frozenCsvChunksLRLLR
theorem frozenCsvChunksLRLL_verified : ",".intercalate frozenCsvChunksLRLL = csvRepr (packedValuesFrom 2500 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRLLL) (b := frozenCsvChunksLRLLR) (start := 2500) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRLLL_verified frozenCsvChunksLRLLR_verified

def frozenCsvChunksLRLRLR : List String := [frozenCsv32] ++ [frozenCsv33]
theorem frozenCsvChunksLRLRLR_verified : ",".intercalate frozenCsvChunksLRLRLR = csvRepr (packedValuesFrom 3200 200) := by
  exact joinCheckedCsv (a := [frozenCsv32]) (b := [frozenCsv33]) (start := 3200) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv32_verified frozenCsv33_verified

def frozenCsvChunksLRLRL : List String := [frozenCsv31] ++ frozenCsvChunksLRLRLR
theorem frozenCsvChunksLRLRL_verified : ",".intercalate frozenCsvChunksLRLRL = csvRepr (packedValuesFrom 3100 300) := by
  exact joinCheckedCsv (a := [frozenCsv31]) (b := frozenCsvChunksLRLRLR) (start := 3100) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv31_verified frozenCsvChunksLRLRLR_verified

def frozenCsvChunksLRLRRR : List String := [frozenCsv35] ++ [frozenCsv36]
theorem frozenCsvChunksLRLRRR_verified : ",".intercalate frozenCsvChunksLRLRRR = csvRepr (packedValuesFrom 3500 200) := by
  exact joinCheckedCsv (a := [frozenCsv35]) (b := [frozenCsv36]) (start := 3500) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv35_verified frozenCsv36_verified

def frozenCsvChunksLRLRR : List String := [frozenCsv34] ++ frozenCsvChunksLRLRRR
theorem frozenCsvChunksLRLRR_verified : ",".intercalate frozenCsvChunksLRLRR = csvRepr (packedValuesFrom 3400 300) := by
  exact joinCheckedCsv (a := [frozenCsv34]) (b := frozenCsvChunksLRLRRR) (start := 3400) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv34_verified frozenCsvChunksLRLRRR_verified

def frozenCsvChunksLRLR : List String := frozenCsvChunksLRLRL ++ frozenCsvChunksLRLRR
theorem frozenCsvChunksLRLR_verified : ",".intercalate frozenCsvChunksLRLR = csvRepr (packedValuesFrom 3100 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRLRL) (b := frozenCsvChunksLRLRR) (start := 3100) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRLRL_verified frozenCsvChunksLRLRR_verified

def frozenCsvChunksLRL : List String := frozenCsvChunksLRLL ++ frozenCsvChunksLRLR
theorem frozenCsvChunksLRL_verified : ",".intercalate frozenCsvChunksLRL = csvRepr (packedValuesFrom 2500 1200) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRLL) (b := frozenCsvChunksLRLR) (start := 2500) (m := 600) (n := 600)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRLL_verified frozenCsvChunksLRLR_verified

def frozenCsvChunksLRRLLR : List String := [frozenCsv38] ++ [frozenCsv39]
theorem frozenCsvChunksLRRLLR_verified : ",".intercalate frozenCsvChunksLRRLLR = csvRepr (packedValuesFrom 3800 200) := by
  exact joinCheckedCsv (a := [frozenCsv38]) (b := [frozenCsv39]) (start := 3800) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv38_verified frozenCsv39_verified

def frozenCsvChunksLRRLL : List String := [frozenCsv37] ++ frozenCsvChunksLRRLLR
theorem frozenCsvChunksLRRLL_verified : ",".intercalate frozenCsvChunksLRRLL = csvRepr (packedValuesFrom 3700 300) := by
  exact joinCheckedCsv (a := [frozenCsv37]) (b := frozenCsvChunksLRRLLR) (start := 3700) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv37_verified frozenCsvChunksLRRLLR_verified

def frozenCsvChunksLRRLRR : List String := [frozenCsv41] ++ [frozenCsv42]
theorem frozenCsvChunksLRRLRR_verified : ",".intercalate frozenCsvChunksLRRLRR = csvRepr (packedValuesFrom 4100 200) := by
  exact joinCheckedCsv (a := [frozenCsv41]) (b := [frozenCsv42]) (start := 4100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv41_verified frozenCsv42_verified

def frozenCsvChunksLRRLR : List String := [frozenCsv40] ++ frozenCsvChunksLRRLRR
theorem frozenCsvChunksLRRLR_verified : ",".intercalate frozenCsvChunksLRRLR = csvRepr (packedValuesFrom 4000 300) := by
  exact joinCheckedCsv (a := [frozenCsv40]) (b := frozenCsvChunksLRRLRR) (start := 4000) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv40_verified frozenCsvChunksLRRLRR_verified

def frozenCsvChunksLRRL : List String := frozenCsvChunksLRRLL ++ frozenCsvChunksLRRLR
theorem frozenCsvChunksLRRL_verified : ",".intercalate frozenCsvChunksLRRL = csvRepr (packedValuesFrom 3700 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRRLL) (b := frozenCsvChunksLRRLR) (start := 3700) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRRLL_verified frozenCsvChunksLRRLR_verified

def frozenCsvChunksLRRRLR : List String := [frozenCsv44] ++ [frozenCsv45]
theorem frozenCsvChunksLRRRLR_verified : ",".intercalate frozenCsvChunksLRRRLR = csvRepr (packedValuesFrom 4400 200) := by
  exact joinCheckedCsv (a := [frozenCsv44]) (b := [frozenCsv45]) (start := 4400) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv44_verified frozenCsv45_verified

def frozenCsvChunksLRRRL : List String := [frozenCsv43] ++ frozenCsvChunksLRRRLR
theorem frozenCsvChunksLRRRL_verified : ",".intercalate frozenCsvChunksLRRRL = csvRepr (packedValuesFrom 4300 300) := by
  exact joinCheckedCsv (a := [frozenCsv43]) (b := frozenCsvChunksLRRRLR) (start := 4300) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv43_verified frozenCsvChunksLRRRLR_verified

def frozenCsvChunksLRRRRL : List String := [frozenCsv46] ++ [frozenCsv47]
theorem frozenCsvChunksLRRRRL_verified : ",".intercalate frozenCsvChunksLRRRRL = csvRepr (packedValuesFrom 4600 200) := by
  exact joinCheckedCsv (a := [frozenCsv46]) (b := [frozenCsv47]) (start := 4600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv46_verified frozenCsv47_verified

def frozenCsvChunksLRRRRR : List String := [frozenCsv48] ++ [frozenCsv49]
theorem frozenCsvChunksLRRRRR_verified : ",".intercalate frozenCsvChunksLRRRRR = csvRepr (packedValuesFrom 4800 200) := by
  exact joinCheckedCsv (a := [frozenCsv48]) (b := [frozenCsv49]) (start := 4800) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv48_verified frozenCsv49_verified

def frozenCsvChunksLRRRR : List String := frozenCsvChunksLRRRRL ++ frozenCsvChunksLRRRRR
theorem frozenCsvChunksLRRRR_verified : ",".intercalate frozenCsvChunksLRRRR = csvRepr (packedValuesFrom 4600 400) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRRRRL) (b := frozenCsvChunksLRRRRR) (start := 4600) (m := 200) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRRRRL_verified frozenCsvChunksLRRRRR_verified

def frozenCsvChunksLRRR : List String := frozenCsvChunksLRRRL ++ frozenCsvChunksLRRRR
theorem frozenCsvChunksLRRR_verified : ",".intercalate frozenCsvChunksLRRR = csvRepr (packedValuesFrom 4300 700) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRRRL) (b := frozenCsvChunksLRRRR) (start := 4300) (m := 300) (n := 400)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRRRL_verified frozenCsvChunksLRRRR_verified

def frozenCsvChunksLRR : List String := frozenCsvChunksLRRL ++ frozenCsvChunksLRRR
theorem frozenCsvChunksLRR_verified : ",".intercalate frozenCsvChunksLRR = csvRepr (packedValuesFrom 3700 1300) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRRL) (b := frozenCsvChunksLRRR) (start := 3700) (m := 600) (n := 700)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRRL_verified frozenCsvChunksLRRR_verified

def frozenCsvChunksLR : List String := frozenCsvChunksLRL ++ frozenCsvChunksLRR
theorem frozenCsvChunksLR_verified : ",".intercalate frozenCsvChunksLR = csvRepr (packedValuesFrom 2500 2500) := by
  exact joinCheckedCsv (a := frozenCsvChunksLRL) (b := frozenCsvChunksLRR) (start := 2500) (m := 1200) (n := 1300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLRL_verified frozenCsvChunksLRR_verified

def frozenCsvChunksL : List String := frozenCsvChunksLL ++ frozenCsvChunksLR
theorem frozenCsvChunksL_verified : ",".intercalate frozenCsvChunksL = csvRepr (packedValuesFrom 0 5000) := by
  exact joinCheckedCsv (a := frozenCsvChunksLL) (b := frozenCsvChunksLR) (start := 0) (m := 2500) (n := 2500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksLL_verified frozenCsvChunksLR_verified

def frozenCsvChunksRLLLLR : List String := [frozenCsv51] ++ [frozenCsv52]
theorem frozenCsvChunksRLLLLR_verified : ",".intercalate frozenCsvChunksRLLLLR = csvRepr (packedValuesFrom 5100 200) := by
  exact joinCheckedCsv (a := [frozenCsv51]) (b := [frozenCsv52]) (start := 5100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv51_verified frozenCsv52_verified

def frozenCsvChunksRLLLL : List String := [frozenCsv50] ++ frozenCsvChunksRLLLLR
theorem frozenCsvChunksRLLLL_verified : ",".intercalate frozenCsvChunksRLLLL = csvRepr (packedValuesFrom 5000 300) := by
  exact joinCheckedCsv (a := [frozenCsv50]) (b := frozenCsvChunksRLLLLR) (start := 5000) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv50_verified frozenCsvChunksRLLLLR_verified

def frozenCsvChunksRLLLRR : List String := [frozenCsv54] ++ [frozenCsv55]
theorem frozenCsvChunksRLLLRR_verified : ",".intercalate frozenCsvChunksRLLLRR = csvRepr (packedValuesFrom 5400 200) := by
  exact joinCheckedCsv (a := [frozenCsv54]) (b := [frozenCsv55]) (start := 5400) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv54_verified frozenCsv55_verified

def frozenCsvChunksRLLLR : List String := [frozenCsv53] ++ frozenCsvChunksRLLLRR
theorem frozenCsvChunksRLLLR_verified : ",".intercalate frozenCsvChunksRLLLR = csvRepr (packedValuesFrom 5300 300) := by
  exact joinCheckedCsv (a := [frozenCsv53]) (b := frozenCsvChunksRLLLRR) (start := 5300) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv53_verified frozenCsvChunksRLLLRR_verified

def frozenCsvChunksRLLL : List String := frozenCsvChunksRLLLL ++ frozenCsvChunksRLLLR
theorem frozenCsvChunksRLLL_verified : ",".intercalate frozenCsvChunksRLLL = csvRepr (packedValuesFrom 5000 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLLLL) (b := frozenCsvChunksRLLLR) (start := 5000) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLLLL_verified frozenCsvChunksRLLLR_verified

def frozenCsvChunksRLLRLR : List String := [frozenCsv57] ++ [frozenCsv58]
theorem frozenCsvChunksRLLRLR_verified : ",".intercalate frozenCsvChunksRLLRLR = csvRepr (packedValuesFrom 5700 200) := by
  exact joinCheckedCsv (a := [frozenCsv57]) (b := [frozenCsv58]) (start := 5700) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv57_verified frozenCsv58_verified

def frozenCsvChunksRLLRL : List String := [frozenCsv56] ++ frozenCsvChunksRLLRLR
theorem frozenCsvChunksRLLRL_verified : ",".intercalate frozenCsvChunksRLLRL = csvRepr (packedValuesFrom 5600 300) := by
  exact joinCheckedCsv (a := [frozenCsv56]) (b := frozenCsvChunksRLLRLR) (start := 5600) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv56_verified frozenCsvChunksRLLRLR_verified

def frozenCsvChunksRLLRRR : List String := [frozenCsv60] ++ [frozenCsv61]
theorem frozenCsvChunksRLLRRR_verified : ",".intercalate frozenCsvChunksRLLRRR = csvRepr (packedValuesFrom 6000 200) := by
  exact joinCheckedCsv (a := [frozenCsv60]) (b := [frozenCsv61]) (start := 6000) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv60_verified frozenCsv61_verified

def frozenCsvChunksRLLRR : List String := [frozenCsv59] ++ frozenCsvChunksRLLRRR
theorem frozenCsvChunksRLLRR_verified : ",".intercalate frozenCsvChunksRLLRR = csvRepr (packedValuesFrom 5900 300) := by
  exact joinCheckedCsv (a := [frozenCsv59]) (b := frozenCsvChunksRLLRRR) (start := 5900) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv59_verified frozenCsvChunksRLLRRR_verified

def frozenCsvChunksRLLR : List String := frozenCsvChunksRLLRL ++ frozenCsvChunksRLLRR
theorem frozenCsvChunksRLLR_verified : ",".intercalate frozenCsvChunksRLLR = csvRepr (packedValuesFrom 5600 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLLRL) (b := frozenCsvChunksRLLRR) (start := 5600) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLLRL_verified frozenCsvChunksRLLRR_verified

def frozenCsvChunksRLL : List String := frozenCsvChunksRLLL ++ frozenCsvChunksRLLR
theorem frozenCsvChunksRLL_verified : ",".intercalate frozenCsvChunksRLL = csvRepr (packedValuesFrom 5000 1200) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLLL) (b := frozenCsvChunksRLLR) (start := 5000) (m := 600) (n := 600)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLLL_verified frozenCsvChunksRLLR_verified

def frozenCsvChunksRLRLLR : List String := [frozenCsv63] ++ [frozenCsv64]
theorem frozenCsvChunksRLRLLR_verified : ",".intercalate frozenCsvChunksRLRLLR = csvRepr (packedValuesFrom 6300 200) := by
  exact joinCheckedCsv (a := [frozenCsv63]) (b := [frozenCsv64]) (start := 6300) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv63_verified frozenCsv64_verified

def frozenCsvChunksRLRLL : List String := [frozenCsv62] ++ frozenCsvChunksRLRLLR
theorem frozenCsvChunksRLRLL_verified : ",".intercalate frozenCsvChunksRLRLL = csvRepr (packedValuesFrom 6200 300) := by
  exact joinCheckedCsv (a := [frozenCsv62]) (b := frozenCsvChunksRLRLLR) (start := 6200) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv62_verified frozenCsvChunksRLRLLR_verified

def frozenCsvChunksRLRLRR : List String := [frozenCsv66] ++ [frozenCsv67]
theorem frozenCsvChunksRLRLRR_verified : ",".intercalate frozenCsvChunksRLRLRR = csvRepr (packedValuesFrom 6600 200) := by
  exact joinCheckedCsv (a := [frozenCsv66]) (b := [frozenCsv67]) (start := 6600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv66_verified frozenCsv67_verified

def frozenCsvChunksRLRLR : List String := [frozenCsv65] ++ frozenCsvChunksRLRLRR
theorem frozenCsvChunksRLRLR_verified : ",".intercalate frozenCsvChunksRLRLR = csvRepr (packedValuesFrom 6500 300) := by
  exact joinCheckedCsv (a := [frozenCsv65]) (b := frozenCsvChunksRLRLRR) (start := 6500) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv65_verified frozenCsvChunksRLRLRR_verified

def frozenCsvChunksRLRL : List String := frozenCsvChunksRLRLL ++ frozenCsvChunksRLRLR
theorem frozenCsvChunksRLRL_verified : ",".intercalate frozenCsvChunksRLRL = csvRepr (packedValuesFrom 6200 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLRLL) (b := frozenCsvChunksRLRLR) (start := 6200) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLRLL_verified frozenCsvChunksRLRLR_verified

def frozenCsvChunksRLRRLR : List String := [frozenCsv69] ++ [frozenCsv70]
theorem frozenCsvChunksRLRRLR_verified : ",".intercalate frozenCsvChunksRLRRLR = csvRepr (packedValuesFrom 6900 200) := by
  exact joinCheckedCsv (a := [frozenCsv69]) (b := [frozenCsv70]) (start := 6900) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv69_verified frozenCsv70_verified

def frozenCsvChunksRLRRL : List String := [frozenCsv68] ++ frozenCsvChunksRLRRLR
theorem frozenCsvChunksRLRRL_verified : ",".intercalate frozenCsvChunksRLRRL = csvRepr (packedValuesFrom 6800 300) := by
  exact joinCheckedCsv (a := [frozenCsv68]) (b := frozenCsvChunksRLRRLR) (start := 6800) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv68_verified frozenCsvChunksRLRRLR_verified

def frozenCsvChunksRLRRRL : List String := [frozenCsv71] ++ [frozenCsv72]
theorem frozenCsvChunksRLRRRL_verified : ",".intercalate frozenCsvChunksRLRRRL = csvRepr (packedValuesFrom 7100 200) := by
  exact joinCheckedCsv (a := [frozenCsv71]) (b := [frozenCsv72]) (start := 7100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv71_verified frozenCsv72_verified

def frozenCsvChunksRLRRRR : List String := [frozenCsv73] ++ [frozenCsv74]
theorem frozenCsvChunksRLRRRR_verified : ",".intercalate frozenCsvChunksRLRRRR = csvRepr (packedValuesFrom 7300 200) := by
  exact joinCheckedCsv (a := [frozenCsv73]) (b := [frozenCsv74]) (start := 7300) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv73_verified frozenCsv74_verified

def frozenCsvChunksRLRRR : List String := frozenCsvChunksRLRRRL ++ frozenCsvChunksRLRRRR
theorem frozenCsvChunksRLRRR_verified : ",".intercalate frozenCsvChunksRLRRR = csvRepr (packedValuesFrom 7100 400) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLRRRL) (b := frozenCsvChunksRLRRRR) (start := 7100) (m := 200) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLRRRL_verified frozenCsvChunksRLRRRR_verified

def frozenCsvChunksRLRR : List String := frozenCsvChunksRLRRL ++ frozenCsvChunksRLRRR
theorem frozenCsvChunksRLRR_verified : ",".intercalate frozenCsvChunksRLRR = csvRepr (packedValuesFrom 6800 700) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLRRL) (b := frozenCsvChunksRLRRR) (start := 6800) (m := 300) (n := 400)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLRRL_verified frozenCsvChunksRLRRR_verified

def frozenCsvChunksRLR : List String := frozenCsvChunksRLRL ++ frozenCsvChunksRLRR
theorem frozenCsvChunksRLR_verified : ",".intercalate frozenCsvChunksRLR = csvRepr (packedValuesFrom 6200 1300) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLRL) (b := frozenCsvChunksRLRR) (start := 6200) (m := 600) (n := 700)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLRL_verified frozenCsvChunksRLRR_verified

def frozenCsvChunksRL : List String := frozenCsvChunksRLL ++ frozenCsvChunksRLR
theorem frozenCsvChunksRL_verified : ",".intercalate frozenCsvChunksRL = csvRepr (packedValuesFrom 5000 2500) := by
  exact joinCheckedCsv (a := frozenCsvChunksRLL) (b := frozenCsvChunksRLR) (start := 5000) (m := 1200) (n := 1300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRLL_verified frozenCsvChunksRLR_verified

def frozenCsvChunksRRLLLR : List String := [frozenCsv76] ++ [frozenCsv77]
theorem frozenCsvChunksRRLLLR_verified : ",".intercalate frozenCsvChunksRRLLLR = csvRepr (packedValuesFrom 7600 200) := by
  exact joinCheckedCsv (a := [frozenCsv76]) (b := [frozenCsv77]) (start := 7600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv76_verified frozenCsv77_verified

def frozenCsvChunksRRLLL : List String := [frozenCsv75] ++ frozenCsvChunksRRLLLR
theorem frozenCsvChunksRRLLL_verified : ",".intercalate frozenCsvChunksRRLLL = csvRepr (packedValuesFrom 7500 300) := by
  exact joinCheckedCsv (a := [frozenCsv75]) (b := frozenCsvChunksRRLLLR) (start := 7500) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv75_verified frozenCsvChunksRRLLLR_verified

def frozenCsvChunksRRLLRR : List String := [frozenCsv79] ++ [frozenCsv80]
theorem frozenCsvChunksRRLLRR_verified : ",".intercalate frozenCsvChunksRRLLRR = csvRepr (packedValuesFrom 7900 200) := by
  exact joinCheckedCsv (a := [frozenCsv79]) (b := [frozenCsv80]) (start := 7900) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv79_verified frozenCsv80_verified

def frozenCsvChunksRRLLR : List String := [frozenCsv78] ++ frozenCsvChunksRRLLRR
theorem frozenCsvChunksRRLLR_verified : ",".intercalate frozenCsvChunksRRLLR = csvRepr (packedValuesFrom 7800 300) := by
  exact joinCheckedCsv (a := [frozenCsv78]) (b := frozenCsvChunksRRLLRR) (start := 7800) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv78_verified frozenCsvChunksRRLLRR_verified

def frozenCsvChunksRRLL : List String := frozenCsvChunksRRLLL ++ frozenCsvChunksRRLLR
theorem frozenCsvChunksRRLL_verified : ",".intercalate frozenCsvChunksRRLL = csvRepr (packedValuesFrom 7500 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRLLL) (b := frozenCsvChunksRRLLR) (start := 7500) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRLLL_verified frozenCsvChunksRRLLR_verified

def frozenCsvChunksRRLRLR : List String := [frozenCsv82] ++ [frozenCsv83]
theorem frozenCsvChunksRRLRLR_verified : ",".intercalate frozenCsvChunksRRLRLR = csvRepr (packedValuesFrom 8200 200) := by
  exact joinCheckedCsv (a := [frozenCsv82]) (b := [frozenCsv83]) (start := 8200) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv82_verified frozenCsv83_verified

def frozenCsvChunksRRLRL : List String := [frozenCsv81] ++ frozenCsvChunksRRLRLR
theorem frozenCsvChunksRRLRL_verified : ",".intercalate frozenCsvChunksRRLRL = csvRepr (packedValuesFrom 8100 300) := by
  exact joinCheckedCsv (a := [frozenCsv81]) (b := frozenCsvChunksRRLRLR) (start := 8100) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv81_verified frozenCsvChunksRRLRLR_verified

def frozenCsvChunksRRLRRR : List String := [frozenCsv85] ++ [frozenCsv86]
theorem frozenCsvChunksRRLRRR_verified : ",".intercalate frozenCsvChunksRRLRRR = csvRepr (packedValuesFrom 8500 200) := by
  exact joinCheckedCsv (a := [frozenCsv85]) (b := [frozenCsv86]) (start := 8500) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv85_verified frozenCsv86_verified

def frozenCsvChunksRRLRR : List String := [frozenCsv84] ++ frozenCsvChunksRRLRRR
theorem frozenCsvChunksRRLRR_verified : ",".intercalate frozenCsvChunksRRLRR = csvRepr (packedValuesFrom 8400 300) := by
  exact joinCheckedCsv (a := [frozenCsv84]) (b := frozenCsvChunksRRLRRR) (start := 8400) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv84_verified frozenCsvChunksRRLRRR_verified

def frozenCsvChunksRRLR : List String := frozenCsvChunksRRLRL ++ frozenCsvChunksRRLRR
theorem frozenCsvChunksRRLR_verified : ",".intercalate frozenCsvChunksRRLR = csvRepr (packedValuesFrom 8100 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRLRL) (b := frozenCsvChunksRRLRR) (start := 8100) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRLRL_verified frozenCsvChunksRRLRR_verified

def frozenCsvChunksRRL : List String := frozenCsvChunksRRLL ++ frozenCsvChunksRRLR
theorem frozenCsvChunksRRL_verified : ",".intercalate frozenCsvChunksRRL = csvRepr (packedValuesFrom 7500 1200) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRLL) (b := frozenCsvChunksRRLR) (start := 7500) (m := 600) (n := 600)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRLL_verified frozenCsvChunksRRLR_verified

def frozenCsvChunksRRRLLR : List String := [frozenCsv88] ++ [frozenCsv89]
theorem frozenCsvChunksRRRLLR_verified : ",".intercalate frozenCsvChunksRRRLLR = csvRepr (packedValuesFrom 8800 200) := by
  exact joinCheckedCsv (a := [frozenCsv88]) (b := [frozenCsv89]) (start := 8800) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv88_verified frozenCsv89_verified

def frozenCsvChunksRRRLL : List String := [frozenCsv87] ++ frozenCsvChunksRRRLLR
theorem frozenCsvChunksRRRLL_verified : ",".intercalate frozenCsvChunksRRRLL = csvRepr (packedValuesFrom 8700 300) := by
  exact joinCheckedCsv (a := [frozenCsv87]) (b := frozenCsvChunksRRRLLR) (start := 8700) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv87_verified frozenCsvChunksRRRLLR_verified

def frozenCsvChunksRRRLRR : List String := [frozenCsv91] ++ [frozenCsv92]
theorem frozenCsvChunksRRRLRR_verified : ",".intercalate frozenCsvChunksRRRLRR = csvRepr (packedValuesFrom 9100 200) := by
  exact joinCheckedCsv (a := [frozenCsv91]) (b := [frozenCsv92]) (start := 9100) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv91_verified frozenCsv92_verified

def frozenCsvChunksRRRLR : List String := [frozenCsv90] ++ frozenCsvChunksRRRLRR
theorem frozenCsvChunksRRRLR_verified : ",".intercalate frozenCsvChunksRRRLR = csvRepr (packedValuesFrom 9000 300) := by
  exact joinCheckedCsv (a := [frozenCsv90]) (b := frozenCsvChunksRRRLRR) (start := 9000) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv90_verified frozenCsvChunksRRRLRR_verified

def frozenCsvChunksRRRL : List String := frozenCsvChunksRRRLL ++ frozenCsvChunksRRRLR
theorem frozenCsvChunksRRRL_verified : ",".intercalate frozenCsvChunksRRRL = csvRepr (packedValuesFrom 8700 600) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRRLL) (b := frozenCsvChunksRRRLR) (start := 8700) (m := 300) (n := 300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRRLL_verified frozenCsvChunksRRRLR_verified

def frozenCsvChunksRRRRLR : List String := [frozenCsv94] ++ [frozenCsv95]
theorem frozenCsvChunksRRRRLR_verified : ",".intercalate frozenCsvChunksRRRRLR = csvRepr (packedValuesFrom 9400 200) := by
  exact joinCheckedCsv (a := [frozenCsv94]) (b := [frozenCsv95]) (start := 9400) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv94_verified frozenCsv95_verified

def frozenCsvChunksRRRRL : List String := [frozenCsv93] ++ frozenCsvChunksRRRRLR
theorem frozenCsvChunksRRRRL_verified : ",".intercalate frozenCsvChunksRRRRL = csvRepr (packedValuesFrom 9300 300) := by
  exact joinCheckedCsv (a := [frozenCsv93]) (b := frozenCsvChunksRRRRLR) (start := 9300) (m := 100) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv93_verified frozenCsvChunksRRRRLR_verified

def frozenCsvChunksRRRRRL : List String := [frozenCsv96] ++ [frozenCsv97]
theorem frozenCsvChunksRRRRRL_verified : ",".intercalate frozenCsvChunksRRRRRL = csvRepr (packedValuesFrom 9600 200) := by
  exact joinCheckedCsv (a := [frozenCsv96]) (b := [frozenCsv97]) (start := 9600) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv96_verified frozenCsv97_verified

def frozenCsvChunksRRRRRR : List String := [frozenCsv98] ++ [frozenCsv99]
theorem frozenCsvChunksRRRRRR_verified : ",".intercalate frozenCsvChunksRRRRRR = csvRepr (packedValuesFrom 9800 200) := by
  exact joinCheckedCsv (a := [frozenCsv98]) (b := [frozenCsv99]) (start := 9800) (m := 100) (n := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsv98_verified frozenCsv99_verified

def frozenCsvChunksRRRRR : List String := frozenCsvChunksRRRRRL ++ frozenCsvChunksRRRRRR
theorem frozenCsvChunksRRRRR_verified : ",".intercalate frozenCsvChunksRRRRR = csvRepr (packedValuesFrom 9600 400) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRRRRL) (b := frozenCsvChunksRRRRRR) (start := 9600) (m := 200) (n := 200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRRRRL_verified frozenCsvChunksRRRRRR_verified

def frozenCsvChunksRRRR : List String := frozenCsvChunksRRRRL ++ frozenCsvChunksRRRRR
theorem frozenCsvChunksRRRR_verified : ",".intercalate frozenCsvChunksRRRR = csvRepr (packedValuesFrom 9300 700) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRRRL) (b := frozenCsvChunksRRRRR) (start := 9300) (m := 300) (n := 400)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRRRL_verified frozenCsvChunksRRRRR_verified

def frozenCsvChunksRRR : List String := frozenCsvChunksRRRL ++ frozenCsvChunksRRRR
theorem frozenCsvChunksRRR_verified : ",".intercalate frozenCsvChunksRRR = csvRepr (packedValuesFrom 8700 1300) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRRL) (b := frozenCsvChunksRRRR) (start := 8700) (m := 600) (n := 700)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRRL_verified frozenCsvChunksRRRR_verified

def frozenCsvChunksRR : List String := frozenCsvChunksRRL ++ frozenCsvChunksRRR
theorem frozenCsvChunksRR_verified : ",".intercalate frozenCsvChunksRR = csvRepr (packedValuesFrom 7500 2500) := by
  exact joinCheckedCsv (a := frozenCsvChunksRRL) (b := frozenCsvChunksRRR) (start := 7500) (m := 1200) (n := 1300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRRL_verified frozenCsvChunksRRR_verified

def frozenCsvChunksR : List String := frozenCsvChunksRL ++ frozenCsvChunksRR
theorem frozenCsvChunksR_verified : ",".intercalate frozenCsvChunksR = csvRepr (packedValuesFrom 5000 5000) := by
  exact joinCheckedCsv (a := frozenCsvChunksRL) (b := frozenCsvChunksRR) (start := 5000) (m := 2500) (n := 2500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksRL_verified frozenCsvChunksRR_verified

def frozenCsvChunks : List String := frozenCsvChunksL ++ frozenCsvChunksR
theorem frozenCsvChunks_verified : ",".intercalate frozenCsvChunks = csvRepr (packedValuesFrom 0 10000) := by
  exact joinCheckedCsv (a := frozenCsvChunksL) (b := frozenCsvChunksR) (start := 0) (m := 5000) (n := 5000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) frozenCsvChunksL_verified frozenCsvChunksR_verified


theorem frozenCsvChunks_eq_target : frozenCsvChunks = greedySquareFullTableChunks := by
  rfl

theorem frozenTable_eq_packed : greedySquareFullTable = (packedValuesFrom 0 10000).toArray := by
  unfold greedySquareFullTable
  rw [← frozenCsvChunks_eq_target, frozenCsvChunks_verified]
  rw [legacySplit_comma _ (csvRepr_singleByte _)]
  change (csvValues (csvRepr (packedValuesFrom 0 10000))).toArray = _
  rw [csvValues_csvRepr]
