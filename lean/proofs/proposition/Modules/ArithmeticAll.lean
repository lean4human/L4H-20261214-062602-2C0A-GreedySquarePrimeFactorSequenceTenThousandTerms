import ArithmeticCertificates00
import ArithmeticCertificates01
import ArithmeticCertificates02
import ArithmeticCertificates03
import ArithmeticCertificates04
import ArithmeticCertificates05
import ArithmeticCertificates06
import ArithmeticCertificates07
import ArithmeticCertificates08
import ArithmeticCertificates09
import ArithmeticCertificates10
import ArithmeticCertificates11
import ArithmeticCertificates12
import ArithmeticCertificates13
import ArithmeticCertificates14
import ArithmeticCertificates15
import ArithmeticCertificates16
import ArithmeticCertificates17
import ArithmeticCertificates18
import ArithmeticCertificates19

theorem squareSumsIn_append (start m n : ℕ) :
    squareSumsIn start (m+n) = squareSumsIn start m ++ squareSumsIn (start+m) n := by
  unfold squareSumsIn
  rw [← List.range'_append_1, List.filter_append]

def greedyGoodSumsLLLLLLL : List ℕ := [14, 28, 39, 46, 55, 56] ++ [66, 92, 94, 98, 112, 117]
theorem greedyGoodSumsLLLLLLLVerified : squareSumsIn 2 128 = greedyGoodSumsLLLLLLL := by
  change squareSumsIn 2 (64+64) = [14, 28, 39, 46, 55, 56] ++ [66, 92, 94, 98, 112, 117]
  rw [squareSumsIn_append, squareSumsFrom2]
  exact congrArg (_ ++ ·) squareSumsFrom66

def greedyGoodSumsLLLLLLR : List ℕ := [132, 155, 158, 183, 184, 186, 188] ++ [196, 198, 203, 224, 255]
theorem greedyGoodSumsLLLLLLRVerified : squareSumsIn 130 128 = greedyGoodSumsLLLLLLR := by
  change squareSumsIn 130 (64+64) = [132, 155, 158, 183, 184, 186, 188] ++ [196, 198, 203, 224, 255]
  rw [squareSumsIn_append, squareSumsFrom130]
  exact congrArg (_ ++ ·) squareSumsFrom194

def greedyGoodSumsLLLLLL : List ℕ := greedyGoodSumsLLLLLLL ++ greedyGoodSumsLLLLLLR
theorem greedyGoodSumsLLLLLLVerified : squareSumsIn 2 256 = greedyGoodSumsLLLLLL := by
  change squareSumsIn 2 (128+128) = greedyGoodSumsLLLLLLL ++ greedyGoodSumsLLLLLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLLLRVerified

def greedyGoodSumsLLLLLRL : List ℕ := [264, 275, 290, 291, 295, 299, 316] ++ [323, 334, 351, 354, 368, 372, 376]
theorem greedyGoodSumsLLLLLRLVerified : squareSumsIn 258 128 = greedyGoodSumsLLLLLRL := by
  change squareSumsIn 258 (64+64) = [264, 275, 290, 291, 295, 299, 316] ++ [323, 334, 351, 354, 368, 372, 376]
  rw [squareSumsIn_append, squareSumsFrom258]
  exact congrArg (_ ++ ·) squareSumsFrom322

def greedyGoodSumsLLLLLRRR : List ℕ := [455, 506, 507] ++ [528, 546, 549, 558]
theorem greedyGoodSumsLLLLLRRRVerified : squareSumsIn 450 128 = greedyGoodSumsLLLLLRRR := by
  change squareSumsIn 450 (64+64) = [455, 506, 507] ++ [528, 546, 549, 558]
  rw [squareSumsIn_append, squareSumsFrom450]
  exact congrArg (_ ++ ·) squareSumsFrom514

def greedyGoodSumsLLLLLRR : List ℕ := [392, 396, 446, 448] ++ greedyGoodSumsLLLLLRRR
theorem greedyGoodSumsLLLLLRRVerified : squareSumsIn 386 192 = greedyGoodSumsLLLLLRR := by
  change squareSumsIn 386 (64+128) = [392, 396, 446, 448] ++ greedyGoodSumsLLLLLRRR
  rw [squareSumsIn_append, squareSumsFrom386]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLLRRRVerified

def greedyGoodSumsLLLLLR : List ℕ := greedyGoodSumsLLLLLRL ++ greedyGoodSumsLLLLLRR
theorem greedyGoodSumsLLLLLRVerified : squareSumsIn 258 320 = greedyGoodSumsLLLLLR := by
  change squareSumsIn 258 (128+192) = greedyGoodSumsLLLLLRL ++ greedyGoodSumsLLLLLRR
  rw [squareSumsIn_append, greedyGoodSumsLLLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLLRRVerified

def greedyGoodSumsLLLLL : List ℕ := greedyGoodSumsLLLLLL ++ greedyGoodSumsLLLLLR
theorem greedyGoodSumsLLLLLVerified : squareSumsIn 2 576 = greedyGoodSumsLLLLL := by
  change squareSumsIn 2 (256+320) = greedyGoodSumsLLLLLL ++ greedyGoodSumsLLLLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLLRVerified

def greedyGoodSumsLLLLRLL : List ℕ := [579, 580, 583, 594, 605, 615, 632] ++ [668, 686, 695]
theorem greedyGoodSumsLLLLRLLVerified : squareSumsIn 578 128 = greedyGoodSumsLLLLRLL := by
  change squareSumsIn 578 (64+64) = [579, 580, 583, 594, 605, 615, 632] ++ [668, 686, 695]
  rw [squareSumsIn_append, squareSumsFrom578]
  exact congrArg (_ ++ ·) squareSumsFrom642

def greedyGoodSumsLLLLRLRR : List ℕ := [770, 775, 784, 792, 799] ++ [834, 873, 878, 892, 896]
theorem greedyGoodSumsLLLLRLRRVerified : squareSumsIn 770 128 = greedyGoodSumsLLLLRLRR := by
  change squareSumsIn 770 (64+64) = [770, 775, 784, 792, 799] ++ [834, 873, 878, 892, 896]
  rw [squareSumsIn_append, squareSumsFrom770]
  exact congrArg (_ ++ ·) squareSumsFrom834

def greedyGoodSumsLLLLRLR : List ℕ := [708, 718, 726, 736, 744, 752, 765] ++ greedyGoodSumsLLLLRLRR
theorem greedyGoodSumsLLLLRLRVerified : squareSumsIn 706 192 = greedyGoodSumsLLLLRLR := by
  change squareSumsIn 706 (64+128) = [708, 718, 726, 736, 744, 752, 765] ++ greedyGoodSumsLLLLRLRR
  rw [squareSumsIn_append, squareSumsFrom706]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRLRRVerified

def greedyGoodSumsLLLLRL : List ℕ := greedyGoodSumsLLLLRLL ++ greedyGoodSumsLLLLRLR
theorem greedyGoodSumsLLLLRLVerified : squareSumsIn 578 320 = greedyGoodSumsLLLLRL := by
  change squareSumsIn 578 (128+192) = greedyGoodSumsLLLLRLL ++ greedyGoodSumsLLLLRLR
  rw [squareSumsIn_append, greedyGoodSumsLLLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRLRVerified

def greedyGoodSumsLLLLRRL : List ℕ := [943, 955, 959] ++ [979, 1012]
theorem greedyGoodSumsLLLLRRLVerified : squareSumsIn 898 128 = greedyGoodSumsLLLLRRL := by
  change squareSumsIn 898 (64+64) = [943, 955, 959] ++ [979, 1012]
  rw [squareSumsIn_append, squareSumsFrom898]
  exact congrArg (_ ++ ·) squareSumsFrom962

def greedyGoodSumsLLLLRRRR : List ℕ := [1092, 1095, 1116, 1146] ++ [1160, 1188, 1191]
theorem greedyGoodSumsLLLLRRRRVerified : squareSumsIn 1090 128 = greedyGoodSumsLLLLRRRR := by
  change squareSumsIn 1090 (64+64) = [1092, 1095, 1116, 1146] ++ [1160, 1188, 1191]
  rw [squareSumsIn_append, squareSumsFrom1090]
  exact congrArg (_ ++ ·) squareSumsFrom1154

def greedyGoodSumsLLLLRRR : List ℕ := [1053, 1056, 1058, 1062] ++ greedyGoodSumsLLLLRRRR
theorem greedyGoodSumsLLLLRRRVerified : squareSumsIn 1026 192 = greedyGoodSumsLLLLRRR := by
  change squareSumsIn 1026 (64+128) = [1053, 1056, 1058, 1062] ++ greedyGoodSumsLLLLRRRR
  rw [squareSumsIn_append, squareSumsFrom1026]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRRRRVerified

def greedyGoodSumsLLLLRR : List ℕ := greedyGoodSumsLLLLRRL ++ greedyGoodSumsLLLLRRR
theorem greedyGoodSumsLLLLRRVerified : squareSumsIn 898 320 = greedyGoodSumsLLLLRR := by
  change squareSumsIn 898 (128+192) = greedyGoodSumsLLLLRRL ++ greedyGoodSumsLLLLRRR
  rw [squareSumsIn_append, greedyGoodSumsLLLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRRRVerified

def greedyGoodSumsLLLLR : List ℕ := greedyGoodSumsLLLLRL ++ greedyGoodSumsLLLLRR
theorem greedyGoodSumsLLLLRVerified : squareSumsIn 578 640 = greedyGoodSumsLLLLR := by
  change squareSumsIn 578 (320+320) = greedyGoodSumsLLLLRL ++ greedyGoodSumsLLLLRR
  rw [squareSumsIn_append, greedyGoodSumsLLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRRVerified

def greedyGoodSumsLLLL : List ℕ := greedyGoodSumsLLLLL ++ greedyGoodSumsLLLLR
theorem greedyGoodSumsLLLLVerified : squareSumsIn 2 1216 = greedyGoodSumsLLLL := by
  change squareSumsIn 2 (576+640) = greedyGoodSumsLLLLL ++ greedyGoodSumsLLLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLLRVerified

def greedyGoodSumsLLLRLLL : List ℕ := [1255, 1264, 1275] ++ [1295, 1336]
theorem greedyGoodSumsLLLRLLLVerified : squareSumsIn 1218 128 = greedyGoodSumsLLLRLLL := by
  change squareSumsIn 1218 (64+64) = [1255, 1264, 1275] ++ [1295, 1336]
  rw [squareSumsIn_append, squareSumsFrom1218]
  exact congrArg (_ ++ ·) squareSumsFrom1282

def greedyGoodSumsLLLRLLRR : List ℕ := [1411, 1416, 1421, 1436, 1450, 1452, 1454, 1472] ++ [1475, 1479, 1488, 1491, 1504, 1506, 1521]
theorem greedyGoodSumsLLLRLLRRVerified : squareSumsIn 1410 128 = greedyGoodSumsLLLRLLRR := by
  change squareSumsIn 1410 (64+64) = [1411, 1416, 1421, 1436, 1450, 1452, 1454, 1472] ++ [1475, 1479, 1488, 1491, 1504, 1506, 1521]
  rw [squareSumsIn_append, squareSumsFrom1410]
  exact congrArg (_ ++ ·) squareSumsFrom1474

def greedyGoodSumsLLLRLLR : List ℕ := [1370, 1372, 1375] ++ greedyGoodSumsLLLRLLRR
theorem greedyGoodSumsLLLRLLRVerified : squareSumsIn 1346 192 = greedyGoodSumsLLLRLLR := by
  change squareSumsIn 1346 (64+128) = [1370, 1372, 1375] ++ greedyGoodSumsLLLRLLRR
  rw [squareSumsIn_append, squareSumsFrom1346]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRLLRRVerified

def greedyGoodSumsLLLRLL : List ℕ := greedyGoodSumsLLLRLLL ++ greedyGoodSumsLLLRLLR
theorem greedyGoodSumsLLLRLLVerified : squareSumsIn 1218 320 = greedyGoodSumsLLLRLL := by
  change squareSumsIn 1218 (128+192) = greedyGoodSumsLLLRLLL ++ greedyGoodSumsLLLRLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRLLRVerified

def greedyGoodSumsLLLRLRL : List ℕ := [1540, 1554, 1568, 1584] ++ [1634, 1638, 1647]
theorem greedyGoodSumsLLLRLRLVerified : squareSumsIn 1538 128 = greedyGoodSumsLLLRLRL := by
  change squareSumsIn 1538 (64+64) = [1540, 1554, 1568, 1584] ++ [1634, 1638, 1647]
  rw [squareSumsIn_append, squareSumsFrom1538]
  exact congrArg (_ ++ ·) squareSumsFrom1602

def greedyGoodSumsLLLRLRRR : List ℕ := [1737, 1756, 1782, 1784, 1792] ++ [1845]
theorem greedyGoodSumsLLLRLRRRVerified : squareSumsIn 1730 128 = greedyGoodSumsLLLRLRRR := by
  change squareSumsIn 1730 (64+64) = [1737, 1756, 1782, 1784, 1792] ++ [1845]
  rw [squareSumsIn_append, squareSumsFrom1730]
  exact congrArg (_ ++ ·) squareSumsFrom1794

def greedyGoodSumsLLLRLRR : List ℕ := [1668, 1674, 1678, 1695, 1703] ++ greedyGoodSumsLLLRLRRR
theorem greedyGoodSumsLLLRLRRVerified : squareSumsIn 1666 192 = greedyGoodSumsLLLRLRR := by
  change squareSumsIn 1666 (64+128) = [1668, 1674, 1678, 1695, 1703] ++ greedyGoodSumsLLLRLRRR
  rw [squareSumsIn_append, squareSumsFrom1666]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRLRRRVerified

def greedyGoodSumsLLLRLR : List ℕ := greedyGoodSumsLLLRLRL ++ greedyGoodSumsLLLRLRR
theorem greedyGoodSumsLLLRLRVerified : squareSumsIn 1538 320 = greedyGoodSumsLLLRLR := by
  change squareSumsIn 1538 (128+192) = greedyGoodSumsLLLRLRL ++ greedyGoodSumsLLLRLRR
  rw [squareSumsIn_append, greedyGoodSumsLLLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRLRRVerified

def greedyGoodSumsLLLRL : List ℕ := greedyGoodSumsLLLRLL ++ greedyGoodSumsLLLRLR
theorem greedyGoodSumsLLLRLVerified : squareSumsIn 1218 640 = greedyGoodSumsLLLRL := by
  change squareSumsIn 1218 (320+320) = greedyGoodSumsLLLRLL ++ greedyGoodSumsLLLRLR
  rw [squareSumsIn_append, greedyGoodSumsLLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRLRVerified

def greedyGoodSumsLLLRRLL : List ℕ := [] ++ []
theorem greedyGoodSumsLLLRRLLVerified : squareSumsIn 1858 128 = greedyGoodSumsLLLRRLL := by
  change squareSumsIn 1858 (64+64) = [] ++ []
  rw [squareSumsIn_append, squareSumsFrom1858]
  exact congrArg (_ ++ ·) squareSumsFrom1922

def greedyGoodSumsLLLRRLRR : List ℕ := [2059, 2112] ++ [2116, 2124, 2130, 2159, 2174]
theorem greedyGoodSumsLLLRRLRRVerified : squareSumsIn 2050 128 = greedyGoodSumsLLLRRLRR := by
  change squareSumsIn 2050 (64+64) = [2059, 2112] ++ [2116, 2124, 2130, 2159, 2174]
  rw [squareSumsIn_append, squareSumsFrom2050]
  exact congrArg (_ ++ ·) squareSumsFrom2114

def greedyGoodSumsLLLRRLR : List ℕ := [2015, 2019, 2024] ++ greedyGoodSumsLLLRRLRR
theorem greedyGoodSumsLLLRRLRVerified : squareSumsIn 1986 192 = greedyGoodSumsLLLRRLR := by
  change squareSumsIn 1986 (64+128) = [2015, 2019, 2024] ++ greedyGoodSumsLLLRRLRR
  rw [squareSumsIn_append, squareSumsFrom1986]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRLRRVerified

def greedyGoodSumsLLLRRL : List ℕ := greedyGoodSumsLLLRRLL ++ greedyGoodSumsLLLRRLR
theorem greedyGoodSumsLLLRRLVerified : squareSumsIn 1858 320 = greedyGoodSumsLLLRRL := by
  change squareSumsIn 1858 (128+192) = greedyGoodSumsLLLRRLL ++ greedyGoodSumsLLLRRLR
  rw [squareSumsIn_append, greedyGoodSumsLLLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRLRVerified

def greedyGoodSumsLLLRRRL : List ℕ := [2178, 2184, 2211, 2219, 2232] ++ [2275, 2292, 2295]
theorem greedyGoodSumsLLLRRRLVerified : squareSumsIn 2178 128 = greedyGoodSumsLLLRRRL := by
  change squareSumsIn 2178 (64+64) = [2178, 2184, 2211, 2219, 2232] ++ [2275, 2292, 2295]
  rw [squareSumsIn_append, squareSumsFrom2178]
  exact congrArg (_ ++ ·) squareSumsFrom2242

def greedyGoodSumsLLLRRRRR : List ℕ := [2376, 2387, 2395, 2418, 2419] ++ [2446, 2491]
theorem greedyGoodSumsLLLRRRRRVerified : squareSumsIn 2370 128 = greedyGoodSumsLLLRRRRR := by
  change squareSumsIn 2370 (64+64) = [2376, 2387, 2395, 2418, 2419] ++ [2446, 2491]
  rw [squareSumsIn_append, squareSumsFrom2370]
  exact congrArg (_ ++ ·) squareSumsFrom2434

def greedyGoodSumsLLLRRRR : List ℕ := [2320] ++ greedyGoodSumsLLLRRRRR
theorem greedyGoodSumsLLLRRRRVerified : squareSumsIn 2306 192 = greedyGoodSumsLLLRRRR := by
  change squareSumsIn 2306 (64+128) = [2320] ++ greedyGoodSumsLLLRRRRR
  rw [squareSumsIn_append, squareSumsFrom2306]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRRRRVerified

def greedyGoodSumsLLLRRR : List ℕ := greedyGoodSumsLLLRRRL ++ greedyGoodSumsLLLRRRR
theorem greedyGoodSumsLLLRRRVerified : squareSumsIn 2178 320 = greedyGoodSumsLLLRRR := by
  change squareSumsIn 2178 (128+192) = greedyGoodSumsLLLRRRL ++ greedyGoodSumsLLLRRRR
  rw [squareSumsIn_append, greedyGoodSumsLLLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRRRVerified

def greedyGoodSumsLLLRR : List ℕ := greedyGoodSumsLLLRRL ++ greedyGoodSumsLLLRRR
theorem greedyGoodSumsLLLRRVerified : squareSumsIn 1858 640 = greedyGoodSumsLLLRR := by
  change squareSumsIn 1858 (320+320) = greedyGoodSumsLLLRRL ++ greedyGoodSumsLLLRRR
  rw [squareSumsIn_append, greedyGoodSumsLLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRRVerified

def greedyGoodSumsLLLR : List ℕ := greedyGoodSumsLLLRL ++ greedyGoodSumsLLLRR
theorem greedyGoodSumsLLLRVerified : squareSumsIn 1218 1280 = greedyGoodSumsLLLR := by
  change squareSumsIn 1218 (640+640) = greedyGoodSumsLLLRL ++ greedyGoodSumsLLLRR
  rw [squareSumsIn_append, greedyGoodSumsLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRRVerified

def greedyGoodSumsLLL : List ℕ := greedyGoodSumsLLLL ++ greedyGoodSumsLLLR
theorem greedyGoodSumsLLLVerified : squareSumsIn 2 2496 = greedyGoodSumsLLL := by
  change squareSumsIn 2 (1216+1280) = greedyGoodSumsLLLL ++ greedyGoodSumsLLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLLRVerified

def greedyGoodSumsLLRLLLL : List ℕ := [2502, 2528] ++ [2619]
theorem greedyGoodSumsLLRLLLLVerified : squareSumsIn 2498 128 = greedyGoodSumsLLRLLLL := by
  change squareSumsIn 2498 (64+64) = [2502, 2528] ++ [2619]
  rw [squareSumsIn_append, squareSumsFrom2498]
  exact congrArg (_ ++ ·) squareSumsFrom2562

def greedyGoodSumsLLRLLLR : List ℕ := [2639, 2672] ++ [2734, 2740, 2744]
theorem greedyGoodSumsLLRLLLRVerified : squareSumsIn 2626 128 = greedyGoodSumsLLRLLLR := by
  change squareSumsIn 2626 (64+64) = [2639, 2672] ++ [2734, 2740, 2744]
  rw [squareSumsIn_append, squareSumsFrom2626]
  exact congrArg (_ ++ ·) squareSumsFrom2690

def greedyGoodSumsLLRLLL : List ℕ := greedyGoodSumsLLRLLLL ++ greedyGoodSumsLLRLLLR
theorem greedyGoodSumsLLRLLLVerified : squareSumsIn 2498 256 = greedyGoodSumsLLRLLL := by
  change squareSumsIn 2498 (128+128) = greedyGoodSumsLLRLLLL ++ greedyGoodSumsLLRLLLR
  rw [squareSumsIn_append, greedyGoodSumsLLRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLLLRVerified

def greedyGoodSumsLLRLLRL : List ℕ := [2805] ++ [2832, 2855, 2872, 2874]
theorem greedyGoodSumsLLRLLRLVerified : squareSumsIn 2754 128 = greedyGoodSumsLLRLLRL := by
  change squareSumsIn 2754 (64+64) = [2805] ++ [2832, 2855, 2872, 2874]
  rw [squareSumsIn_append, squareSumsFrom2754]
  exact congrArg (_ ++ ·) squareSumsFrom2818

def greedyGoodSumsLLRLLRRR : List ℕ := [2976, 3002, 3008] ++ [3012, 3025, 3043, 3059, 3063]
theorem greedyGoodSumsLLRLLRRRVerified : squareSumsIn 2946 128 = greedyGoodSumsLLRLLRRR := by
  change squareSumsIn 2946 (64+64) = [2976, 3002, 3008] ++ [3012, 3025, 3043, 3059, 3063]
  rw [squareSumsIn_append, squareSumsFrom2946]
  exact congrArg (_ ++ ·) squareSumsFrom3010

def greedyGoodSumsLLRLLRR : List ℕ := [2882, 2900, 2904, 2908, 2944] ++ greedyGoodSumsLLRLLRRR
theorem greedyGoodSumsLLRLLRRVerified : squareSumsIn 2882 192 = greedyGoodSumsLLRLLRR := by
  change squareSumsIn 2882 (64+128) = [2882, 2900, 2904, 2908, 2944] ++ greedyGoodSumsLLRLLRRR
  rw [squareSumsIn_append, squareSumsFrom2882]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLLRRRVerified

def greedyGoodSumsLLRLLR : List ℕ := greedyGoodSumsLLRLLRL ++ greedyGoodSumsLLRLLRR
theorem greedyGoodSumsLLRLLRVerified : squareSumsIn 2754 320 = greedyGoodSumsLLRLLR := by
  change squareSumsIn 2754 (128+192) = greedyGoodSumsLLRLLRL ++ greedyGoodSumsLLRLLRR
  rw [squareSumsIn_append, greedyGoodSumsLLRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLLRRVerified

def greedyGoodSumsLLRLL : List ℕ := greedyGoodSumsLLRLLL ++ greedyGoodSumsLLRLLR
theorem greedyGoodSumsLLRLLVerified : squareSumsIn 2498 576 = greedyGoodSumsLLRLL := by
  change squareSumsIn 2498 (256+320) = greedyGoodSumsLLRLLL ++ greedyGoodSumsLLRLLR
  rw [squareSumsIn_append, greedyGoodSumsLLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLLRVerified

def greedyGoodSumsLLRLRLL : List ℕ := [3075, 3080, 3108, 3111, 3136] ++ [3159, 3168, 3170, 3185, 3186]
theorem greedyGoodSumsLLRLRLLVerified : squareSumsIn 3074 128 = greedyGoodSumsLLRLRLL := by
  change squareSumsIn 3074 (64+64) = [3075, 3080, 3108, 3111, 3136] ++ [3159, 3168, 3170, 3185, 3186]
  rw [squareSumsIn_append, squareSumsFrom3074]
  exact congrArg (_ ++ ·) squareSumsFrom3138

def greedyGoodSumsLLRLRLRR : List ℕ := [3268, 3276, 3285] ++ [3336, 3348, 3356, 3363]
theorem greedyGoodSumsLLRLRLRRVerified : squareSumsIn 3266 128 = greedyGoodSumsLLRLRLRR := by
  change squareSumsIn 3266 (64+64) = [3268, 3276, 3285] ++ [3336, 3348, 3356, 3363]
  rw [squareSumsIn_append, squareSumsFrom3266]
  exact congrArg (_ ++ ·) squareSumsFrom3330

def greedyGoodSumsLLRLRLR : List ℕ := [] ++ greedyGoodSumsLLRLRLRR
theorem greedyGoodSumsLLRLRLRVerified : squareSumsIn 3202 192 = greedyGoodSumsLLRLRLR := by
  change squareSumsIn 3202 (64+128) = [] ++ greedyGoodSumsLLRLRLRR
  rw [squareSumsIn_append, squareSumsFrom3202]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRLRRVerified

def greedyGoodSumsLLRLRL : List ℕ := greedyGoodSumsLLRLRLL ++ greedyGoodSumsLLRLRLR
theorem greedyGoodSumsLLRLRLVerified : squareSumsIn 3074 320 = greedyGoodSumsLLRLRL := by
  change squareSumsIn 3074 (128+192) = greedyGoodSumsLLRLRLL ++ greedyGoodSumsLLRLRLR
  rw [squareSumsIn_append, greedyGoodSumsLLRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRLRVerified

def greedyGoodSumsLLRLRRL : List ℕ := [3410, 3426, 3438, 3443] ++ [3459, 3475, 3503, 3512]
theorem greedyGoodSumsLLRLRRLVerified : squareSumsIn 3394 128 = greedyGoodSumsLLRLRRL := by
  change squareSumsIn 3394 (64+64) = [3410, 3426, 3438, 3443] ++ [3459, 3475, 3503, 3512]
  rw [squareSumsIn_append, squareSumsFrom3394]
  exact congrArg (_ ++ ·) squareSumsFrom3458

def greedyGoodSumsLLRLRRRR : List ℕ := [] ++ [3694]
theorem greedyGoodSumsLLRLRRRRVerified : squareSumsIn 3586 128 = greedyGoodSumsLLRLRRRR := by
  change squareSumsIn 3586 (64+64) = [] ++ [3694]
  rw [squareSumsIn_append, squareSumsFrom3586]
  exact congrArg (_ ++ ·) squareSumsFrom3650

def greedyGoodSumsLLRLRRR : List ℕ := [3531, 3564, 3568, 3573, 3584] ++ greedyGoodSumsLLRLRRRR
theorem greedyGoodSumsLLRLRRRVerified : squareSumsIn 3522 192 = greedyGoodSumsLLRLRRR := by
  change squareSumsIn 3522 (64+128) = [3531, 3564, 3568, 3573, 3584] ++ greedyGoodSumsLLRLRRRR
  rw [squareSumsIn_append, squareSumsFrom3522]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRRRRVerified

def greedyGoodSumsLLRLRR : List ℕ := greedyGoodSumsLLRLRRL ++ greedyGoodSumsLLRLRRR
theorem greedyGoodSumsLLRLRRVerified : squareSumsIn 3394 320 = greedyGoodSumsLLRLRR := by
  change squareSumsIn 3394 (128+192) = greedyGoodSumsLLRLRRL ++ greedyGoodSumsLLRLRRR
  rw [squareSumsIn_append, greedyGoodSumsLLRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRRRVerified

def greedyGoodSumsLLRLR : List ℕ := greedyGoodSumsLLRLRL ++ greedyGoodSumsLLRLRR
theorem greedyGoodSumsLLRLRVerified : squareSumsIn 3074 640 = greedyGoodSumsLLRLR := by
  change squareSumsIn 3074 (320+320) = greedyGoodSumsLLRLRL ++ greedyGoodSumsLLRLRR
  rw [squareSumsIn_append, greedyGoodSumsLLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRRVerified

def greedyGoodSumsLLRL : List ℕ := greedyGoodSumsLLRLL ++ greedyGoodSumsLLRLR
theorem greedyGoodSumsLLRLVerified : squareSumsIn 2498 1216 = greedyGoodSumsLLRL := by
  change squareSumsIn 2498 (576+640) = greedyGoodSumsLLRLL ++ greedyGoodSumsLLRLR
  rw [squareSumsIn_append, greedyGoodSumsLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRLRVerified

def greedyGoodSumsLLRRLLL : List ℕ := [3770] ++ [3815, 3822, 3825]
theorem greedyGoodSumsLLRRLLLVerified : squareSumsIn 3714 128 = greedyGoodSumsLLRRLLL := by
  change squareSumsIn 3714 (64+64) = [3770] ++ [3815, 3822, 3825]
  rw [squareSumsIn_append, squareSumsFrom3714]
  exact congrArg (_ ++ ·) squareSumsFrom3778

def greedyGoodSumsLLRRLLRR : List ℕ := [3959] ++ [3979, 3983, 3990]
theorem greedyGoodSumsLLRRLLRRVerified : squareSumsIn 3906 128 = greedyGoodSumsLLRRLLRR := by
  change squareSumsIn 3906 (64+64) = [3959] ++ [3979, 3983, 3990]
  rw [squareSumsIn_append, squareSumsFrom3906]
  exact congrArg (_ ++ ·) squareSumsFrom3970

def greedyGoodSumsLLRRLLR : List ℕ := [3850, 3875, 3887] ++ greedyGoodSumsLLRRLLRR
theorem greedyGoodSumsLLRRLLRVerified : squareSumsIn 3842 192 = greedyGoodSumsLLRRLLR := by
  change squareSumsIn 3842 (64+128) = [3850, 3875, 3887] ++ greedyGoodSumsLLRRLLRR
  rw [squareSumsIn_append, squareSumsFrom3842]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRLLRRVerified

def greedyGoodSumsLLRRLL : List ℕ := greedyGoodSumsLLRRLLL ++ greedyGoodSumsLLRRLLR
theorem greedyGoodSumsLLRRLLVerified : squareSumsIn 3714 320 = greedyGoodSumsLLRRLL := by
  change squareSumsIn 3714 (128+192) = greedyGoodSumsLLRRLLL ++ greedyGoodSumsLLRRLLR
  rw [squareSumsIn_append, greedyGoodSumsLLRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRLLRVerified

def greedyGoodSumsLLRRLRL : List ℕ := [4043, 4048, 4063] ++ [4154]
theorem greedyGoodSumsLLRRLRLVerified : squareSumsIn 4034 128 = greedyGoodSumsLLRRLRL := by
  change squareSumsIn 4034 (64+64) = [4043, 4048, 4063] ++ [4154]
  rw [squareSumsIn_append, squareSumsFrom4034]
  exact congrArg (_ ++ ·) squareSumsFrom4098

def greedyGoodSumsLLRRLRRR : List ℕ := [4232, 4248, 4260, 4279] ++ [4335, 4343, 4348]
theorem greedyGoodSumsLLRRLRRRVerified : squareSumsIn 4226 128 = greedyGoodSumsLLRRLRRR := by
  change squareSumsIn 4226 (64+64) = [4232, 4248, 4260, 4279] ++ [4335, 4343, 4348]
  rw [squareSumsIn_append, squareSumsFrom4226]
  exact congrArg (_ ++ ·) squareSumsFrom4290

def greedyGoodSumsLLRRLRR : List ℕ := [4199, 4215, 4223, 4224] ++ greedyGoodSumsLLRRLRRR
theorem greedyGoodSumsLLRRLRRVerified : squareSumsIn 4162 192 = greedyGoodSumsLLRRLRR := by
  change squareSumsIn 4162 (64+128) = [4199, 4215, 4223, 4224] ++ greedyGoodSumsLLRRLRRR
  rw [squareSumsIn_append, squareSumsFrom4162]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRLRRRVerified

def greedyGoodSumsLLRRLR : List ℕ := greedyGoodSumsLLRRLRL ++ greedyGoodSumsLLRRLRR
theorem greedyGoodSumsLLRRLRVerified : squareSumsIn 4034 320 = greedyGoodSumsLLRRLR := by
  change squareSumsIn 4034 (128+192) = greedyGoodSumsLLRRLRL ++ greedyGoodSumsLLRRLRR
  rw [squareSumsIn_append, greedyGoodSumsLLRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRLRRVerified

def greedyGoodSumsLLRRL : List ℕ := greedyGoodSumsLLRRLL ++ greedyGoodSumsLLRRLR
theorem greedyGoodSumsLLRRLVerified : squareSumsIn 3714 640 = greedyGoodSumsLLRRL := by
  change squareSumsIn 3714 (320+320) = greedyGoodSumsLLRRLL ++ greedyGoodSumsLLRRLR
  rw [squareSumsIn_append, greedyGoodSumsLLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRLRVerified

def greedyGoodSumsLLRRRLL : List ℕ := [4356, 4368, 4370, 4371, 4414] ++ [4418, 4437, 4464, 4466, 4473]
theorem greedyGoodSumsLLRRRLLVerified : squareSumsIn 4354 128 = greedyGoodSumsLLRRRLL := by
  change squareSumsIn 4354 (64+64) = [4356, 4368, 4370, 4371, 4414] ++ [4418, 4437, 4464, 4466, 4473]
  rw [squareSumsIn_append, squareSumsFrom4354]
  exact congrArg (_ ++ ·) squareSumsFrom4418

def greedyGoodSumsLLRRRLRR : List ℕ := [4551, 4559, 4563, 4578, 4584] ++ [4640, 4662]
theorem greedyGoodSumsLLRRRLRRVerified : squareSumsIn 4546 128 = greedyGoodSumsLLRRRLRR := by
  change squareSumsIn 4546 (64+64) = [4551, 4559, 4563, 4578, 4584] ++ [4640, 4662]
  rw [squareSumsIn_append, squareSumsFrom4546]
  exact congrArg (_ ++ ·) squareSumsFrom4610

def greedyGoodSumsLLRRRLR : List ℕ := [4514, 4518] ++ greedyGoodSumsLLRRRLRR
theorem greedyGoodSumsLLRRRLRVerified : squareSumsIn 4482 192 = greedyGoodSumsLLRRRLR := by
  change squareSumsIn 4482 (64+128) = [4514, 4518] ++ greedyGoodSumsLLRRRLRR
  rw [squareSumsIn_append, squareSumsFrom4482]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRLRRVerified

def greedyGoodSumsLLRRRL : List ℕ := greedyGoodSumsLLRRRLL ++ greedyGoodSumsLLRRRLR
theorem greedyGoodSumsLLRRRLVerified : squareSumsIn 4354 320 = greedyGoodSumsLLRRRL := by
  change squareSumsIn 4354 (128+192) = greedyGoodSumsLLRRRLL ++ greedyGoodSumsLLRRRLR
  rw [squareSumsIn_append, greedyGoodSumsLLRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRLRVerified

def greedyGoodSumsLLRRRRL : List ℕ := [4690, 4706] ++ [4752, 4775, 4791, 4798]
theorem greedyGoodSumsLLRRRRLVerified : squareSumsIn 4674 128 = greedyGoodSumsLLRRRRL := by
  change squareSumsIn 4674 (64+64) = [4690, 4706] ++ [4752, 4775, 4791, 4798]
  rw [squareSumsIn_append, squareSumsFrom4674]
  exact congrArg (_ ++ ·) squareSumsFrom4738

def greedyGoodSumsLLRRRRRR : List ℕ := [4892, 4914] ++ [4941]
theorem greedyGoodSumsLLRRRRRRVerified : squareSumsIn 4866 128 = greedyGoodSumsLLRRRRRR := by
  change squareSumsIn 4866 (64+64) = [4892, 4914] ++ [4941]
  rw [squareSumsIn_append, squareSumsFrom4866]
  exact congrArg (_ ++ ·) squareSumsFrom4930

def greedyGoodSumsLLRRRRR : List ℕ := [4802, 4805, 4836, 4843] ++ greedyGoodSumsLLRRRRRR
theorem greedyGoodSumsLLRRRRRVerified : squareSumsIn 4802 192 = greedyGoodSumsLLRRRRR := by
  change squareSumsIn 4802 (64+128) = [4802, 4805, 4836, 4843] ++ greedyGoodSumsLLRRRRRR
  rw [squareSumsIn_append, squareSumsFrom4802]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRRRRVerified

def greedyGoodSumsLLRRRR : List ℕ := greedyGoodSumsLLRRRRL ++ greedyGoodSumsLLRRRRR
theorem greedyGoodSumsLLRRRRVerified : squareSumsIn 4674 320 = greedyGoodSumsLLRRRR := by
  change squareSumsIn 4674 (128+192) = greedyGoodSumsLLRRRRL ++ greedyGoodSumsLLRRRRR
  rw [squareSumsIn_append, greedyGoodSumsLLRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRRRVerified

def greedyGoodSumsLLRRR : List ℕ := greedyGoodSumsLLRRRL ++ greedyGoodSumsLLRRRR
theorem greedyGoodSumsLLRRRVerified : squareSumsIn 4354 640 = greedyGoodSumsLLRRR := by
  change squareSumsIn 4354 (320+320) = greedyGoodSumsLLRRRL ++ greedyGoodSumsLLRRRR
  rw [squareSumsIn_append, greedyGoodSumsLLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRRVerified

def greedyGoodSumsLLRR : List ℕ := greedyGoodSumsLLRRL ++ greedyGoodSumsLLRRR
theorem greedyGoodSumsLLRRVerified : squareSumsIn 3714 1280 = greedyGoodSumsLLRR := by
  change squareSumsIn 3714 (640+640) = greedyGoodSumsLLRRL ++ greedyGoodSumsLLRRR
  rw [squareSumsIn_append, greedyGoodSumsLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRRVerified

def greedyGoodSumsLLR : List ℕ := greedyGoodSumsLLRL ++ greedyGoodSumsLLRR
theorem greedyGoodSumsLLRVerified : squareSumsIn 2498 2496 = greedyGoodSumsLLR := by
  change squareSumsIn 2498 (1216+1280) = greedyGoodSumsLLRL ++ greedyGoodSumsLLRR
  rw [squareSumsIn_append, greedyGoodSumsLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRRVerified

def greedyGoodSumsLL : List ℕ := greedyGoodSumsLLL ++ greedyGoodSumsLLR
theorem greedyGoodSumsLLVerified : squareSumsIn 2 4992 = greedyGoodSumsLL := by
  change squareSumsIn 2 (2496+2496) = greedyGoodSumsLLL ++ greedyGoodSumsLLR
  rw [squareSumsIn_append, greedyGoodSumsLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLLRVerified

def greedyGoodSumsLRLLLLL : List ℕ := [5004, 5005, 5015, 5022, 5056] ++ [5063, 5085, 5095]
theorem greedyGoodSumsLRLLLLLVerified : squareSumsIn 4994 128 = greedyGoodSumsLRLLLLL := by
  change squareSumsIn 4994 (64+64) = [5004, 5005, 5015, 5022, 5056] ++ [5063, 5085, 5095]
  rw [squareSumsIn_append, squareSumsFrom4994]
  exact congrArg (_ ++ ·) squareSumsFrom5058

def greedyGoodSumsLRLLLLR : List ℕ := [5151, 5183] ++ [5211, 5219]
theorem greedyGoodSumsLRLLLLRVerified : squareSumsIn 5122 128 = greedyGoodSumsLRLLLLR := by
  change squareSumsIn 5122 (64+64) = [5151, 5183] ++ [5211, 5219]
  rw [squareSumsIn_append, squareSumsFrom5122]
  exact congrArg (_ ++ ·) squareSumsFrom5186

def greedyGoodSumsLRLLLL : List ℕ := greedyGoodSumsLRLLLLL ++ greedyGoodSumsLRLLLLR
theorem greedyGoodSumsLRLLLLVerified : squareSumsIn 4994 256 = greedyGoodSumsLRLLLL := by
  change squareSumsIn 4994 (128+128) = greedyGoodSumsLRLLLLL ++ greedyGoodSumsLRLLLLR
  rw [squareSumsIn_append, greedyGoodSumsLRLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLLLRVerified

def greedyGoodSumsLRLLLRL : List ℕ := [5295] ++ [5344, 5346, 5359]
theorem greedyGoodSumsLRLLLRLVerified : squareSumsIn 5250 128 = greedyGoodSumsLRLLLRL := by
  change squareSumsIn 5250 (64+64) = [5295] ++ [5344, 5346, 5359]
  rw [squareSumsIn_append, squareSumsFrom5250]
  exact congrArg (_ ++ ·) squareSumsFrom5314

def greedyGoodSumsLRLLLRRR : List ℕ := [5468, 5474, 5475, 5480, 5488, 5491, 5495] ++ [5535, 5551, 5566]
theorem greedyGoodSumsLRLLLRRRVerified : squareSumsIn 5442 128 = greedyGoodSumsLRLLLRRR := by
  change squareSumsIn 5442 (64+64) = [5468, 5474, 5475, 5480, 5488, 5491, 5495] ++ [5535, 5551, 5566]
  rw [squareSumsIn_append, squareSumsFrom5442]
  exact congrArg (_ ++ ·) squareSumsFrom5506

def greedyGoodSumsLRLLLRR : List ℕ := [5390] ++ greedyGoodSumsLRLLLRRR
theorem greedyGoodSumsLRLLLRRVerified : squareSumsIn 5378 192 = greedyGoodSumsLRLLLRR := by
  change squareSumsIn 5378 (64+128) = [5390] ++ greedyGoodSumsLRLLLRRR
  rw [squareSumsIn_append, squareSumsFrom5378]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLLRRRVerified

def greedyGoodSumsLRLLLR : List ℕ := greedyGoodSumsLRLLLRL ++ greedyGoodSumsLRLLLRR
theorem greedyGoodSumsLRLLLRVerified : squareSumsIn 5250 320 = greedyGoodSumsLRLLLR := by
  change squareSumsIn 5250 (128+192) = greedyGoodSumsLRLLLRL ++ greedyGoodSumsLRLLLRR
  rw [squareSumsIn_append, greedyGoodSumsLRLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLLRRVerified

def greedyGoodSumsLRLLL : List ℕ := greedyGoodSumsLRLLLL ++ greedyGoodSumsLRLLLR
theorem greedyGoodSumsLRLLLVerified : squareSumsIn 4994 576 = greedyGoodSumsLRLLL := by
  change squareSumsIn 4994 (256+320) = greedyGoodSumsLRLLLL ++ greedyGoodSumsLRLLLR
  rw [squareSumsIn_append, greedyGoodSumsLRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLLRVerified

def greedyGoodSumsLRLLRLL : List ℕ := [] ++ [5664, 5690]
theorem greedyGoodSumsLRLLRLLVerified : squareSumsIn 5570 128 = greedyGoodSumsLRLLRLL := by
  change squareSumsIn 5570 (64+64) = [] ++ [5664, 5690]
  rw [squareSumsIn_append, squareSumsFrom5570]
  exact congrArg (_ ++ ·) squareSumsFrom5634

def greedyGoodSumsLRLLRLRR : List ℕ := [5764, 5766, 5799, 5800, 5808, 5816] ++ [5887, 5888]
theorem greedyGoodSumsLRLLRLRRVerified : squareSumsIn 5762 128 = greedyGoodSumsLRLLRLRR := by
  change squareSumsIn 5762 (64+64) = [5764, 5766, 5799, 5800, 5808, 5816] ++ [5887, 5888]
  rw [squareSumsIn_append, squareSumsFrom5762]
  exact congrArg (_ ++ ·) squareSumsFrom5826

def greedyGoodSumsLRLLRLR : List ℕ := [5744, 5748, 5755] ++ greedyGoodSumsLRLLRLRR
theorem greedyGoodSumsLRLLRLRVerified : squareSumsIn 5698 192 = greedyGoodSumsLRLLRLR := by
  change squareSumsIn 5698 (64+128) = [5744, 5748, 5755] ++ greedyGoodSumsLRLLRLRR
  rw [squareSumsIn_append, squareSumsFrom5698]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRLRRVerified

def greedyGoodSumsLRLLRL : List ℕ := greedyGoodSumsLRLLRLL ++ greedyGoodSumsLRLLRLR
theorem greedyGoodSumsLRLLRLVerified : squareSumsIn 5570 320 = greedyGoodSumsLRLLRL := by
  change squareSumsIn 5570 (128+192) = greedyGoodSumsLRLLRLL ++ greedyGoodSumsLRLLRLR
  rw [squareSumsIn_append, greedyGoodSumsLRLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRLRVerified

def greedyGoodSumsLRLLRRL : List ℕ := [5915, 5952] ++ [6004, 6006, 6016]
theorem greedyGoodSumsLRLLRRLVerified : squareSumsIn 5890 128 = greedyGoodSumsLRLLRRL := by
  change squareSumsIn 5890 (64+64) = [5915, 5952] ++ [6004, 6006, 6016]
  rw [squareSumsIn_append, squareSumsFrom5890]
  exact congrArg (_ ++ ·) squareSumsFrom5954

def greedyGoodSumsLRLLRRRR : List ℕ := [6095, 6114, 6137] ++ [6160]
theorem greedyGoodSumsLRLLRRRRVerified : squareSumsIn 6082 128 = greedyGoodSumsLRLLRRRR := by
  change squareSumsIn 6082 (64+64) = [6095, 6114, 6137] ++ [6160]
  rw [squareSumsIn_append, squareSumsFrom6082]
  exact congrArg (_ ++ ·) squareSumsFrom6146

def greedyGoodSumsLRLLRRR : List ℕ := [6018, 6024, 6046, 6057] ++ greedyGoodSumsLRLLRRRR
theorem greedyGoodSumsLRLLRRRVerified : squareSumsIn 6018 192 = greedyGoodSumsLRLLRRR := by
  change squareSumsIn 6018 (64+128) = [6018, 6024, 6046, 6057] ++ greedyGoodSumsLRLLRRRR
  rw [squareSumsIn_append, squareSumsFrom6018]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRRRRVerified

def greedyGoodSumsLRLLRR : List ℕ := greedyGoodSumsLRLLRRL ++ greedyGoodSumsLRLLRRR
theorem greedyGoodSumsLRLLRRVerified : squareSumsIn 5890 320 = greedyGoodSumsLRLLRR := by
  change squareSumsIn 5890 (128+192) = greedyGoodSumsLRLLRRL ++ greedyGoodSumsLRLLRRR
  rw [squareSumsIn_append, greedyGoodSumsLRLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRRRVerified

def greedyGoodSumsLRLLR : List ℕ := greedyGoodSumsLRLLRL ++ greedyGoodSumsLRLLRR
theorem greedyGoodSumsLRLLRVerified : squareSumsIn 5570 640 = greedyGoodSumsLRLLR := by
  change squareSumsIn 5570 (320+320) = greedyGoodSumsLRLLRL ++ greedyGoodSumsLRLLRR
  rw [squareSumsIn_append, greedyGoodSumsLRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRRVerified

def greedyGoodSumsLRLL : List ℕ := greedyGoodSumsLRLLL ++ greedyGoodSumsLRLLR
theorem greedyGoodSumsLRLLVerified : squareSumsIn 4994 1216 = greedyGoodSumsLRLL := by
  change squareSumsIn 4994 (576+640) = greedyGoodSumsLRLLL ++ greedyGoodSumsLRLLR
  rw [squareSumsIn_append, greedyGoodSumsLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLLRVerified

def greedyGoodSumsLRLRLLL : List ℕ := [6216, 6266, 6272] ++ [6275, 6336]
theorem greedyGoodSumsLRLRLLLVerified : squareSumsIn 6210 128 = greedyGoodSumsLRLRLLL := by
  change squareSumsIn 6210 (64+64) = [6216, 6266, 6272] ++ [6275, 6336]
  rw [squareSumsIn_append, squareSumsFrom6210]
  exact congrArg (_ ++ ·) squareSumsFrom6274

def greedyGoodSumsLRLRLLRR : List ℕ := [6413, 6455] ++ [6475, 6495, 6511]
theorem greedyGoodSumsLRLRLLRRVerified : squareSumsIn 6402 128 = greedyGoodSumsLRLRLLRR := by
  change squareSumsIn 6402 (64+64) = [6413, 6455] ++ [6475, 6495, 6511]
  rw [squareSumsIn_append, squareSumsFrom6402]
  exact congrArg (_ ++ ·) squareSumsFrom6466

def greedyGoodSumsLRLRLLR : List ℕ := [6339, 6340, 6372, 6375, 6390] ++ greedyGoodSumsLRLRLLRR
theorem greedyGoodSumsLRLRLLRVerified : squareSumsIn 6338 192 = greedyGoodSumsLRLRLLR := by
  change squareSumsIn 6338 (64+128) = [6339, 6340, 6372, 6375, 6390] ++ greedyGoodSumsLRLRLLRR
  rw [squareSumsIn_append, squareSumsFrom6338]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRLLRRVerified

def greedyGoodSumsLRLRLL : List ℕ := greedyGoodSumsLRLRLLL ++ greedyGoodSumsLRLRLLR
theorem greedyGoodSumsLRLRLLVerified : squareSumsIn 6210 320 = greedyGoodSumsLRLRLL := by
  change squareSumsIn 6210 (128+192) = greedyGoodSumsLRLRLLL ++ greedyGoodSumsLRLRLLR
  rw [squareSumsIn_append, greedyGoodSumsLRLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRLLRVerified

def greedyGoodSumsLRLRLRL : List ℕ := [6534, 6536, 6552, 6554, 6578, 6583, 6591] ++ [6594, 6633, 6655]
theorem greedyGoodSumsLRLRLRLVerified : squareSumsIn 6530 128 = greedyGoodSumsLRLRLRL := by
  change squareSumsIn 6530 (64+64) = [6534, 6536, 6552, 6554, 6578, 6583, 6591] ++ [6594, 6633, 6655]
  rw [squareSumsIn_append, squareSumsFrom6530]
  exact congrArg (_ ++ ·) squareSumsFrom6594

def greedyGoodSumsLRLRLRRR : List ℕ := [] ++ [6815, 6820, 6842]
theorem greedyGoodSumsLRLRLRRRVerified : squareSumsIn 6722 128 = greedyGoodSumsLRLRLRRR := by
  change squareSumsIn 6722 (64+64) = [] ++ [6815, 6820, 6842]
  rw [squareSumsIn_append, squareSumsFrom6722]
  exact congrArg (_ ++ ·) squareSumsFrom6786

def greedyGoodSumsLRLRLRR : List ℕ := [6672, 6695, 6696, 6712, 6713] ++ greedyGoodSumsLRLRLRRR
theorem greedyGoodSumsLRLRLRRVerified : squareSumsIn 6658 192 = greedyGoodSumsLRLRLRR := by
  change squareSumsIn 6658 (64+128) = [6672, 6695, 6696, 6712, 6713] ++ greedyGoodSumsLRLRLRRR
  rw [squareSumsIn_append, squareSumsFrom6658]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRLRRRVerified

def greedyGoodSumsLRLRLR : List ℕ := greedyGoodSumsLRLRLRL ++ greedyGoodSumsLRLRLRR
theorem greedyGoodSumsLRLRLRVerified : squareSumsIn 6530 320 = greedyGoodSumsLRLRLR := by
  change squareSumsIn 6530 (128+192) = greedyGoodSumsLRLRLRL ++ greedyGoodSumsLRLRLRR
  rw [squareSumsIn_append, greedyGoodSumsLRLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRLRRVerified

def greedyGoodSumsLRLRL : List ℕ := greedyGoodSumsLRLRLL ++ greedyGoodSumsLRLRLR
theorem greedyGoodSumsLRLRLVerified : squareSumsIn 6210 640 = greedyGoodSumsLRLRL := by
  change squareSumsIn 6210 (320+320) = greedyGoodSumsLRLRLL ++ greedyGoodSumsLRLRLR
  rw [squareSumsIn_append, greedyGoodSumsLRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRLRVerified

def greedyGoodSumsLRLRRLL : List ℕ := [6850, 6852, 6875, 6876, 6877, 6885, 6906] ++ [6963]
theorem greedyGoodSumsLRLRRLLVerified : squareSumsIn 6850 128 = greedyGoodSumsLRLRRLL := by
  change squareSumsIn 6850 (64+64) = [6850, 6852, 6875, 6876, 6877, 6885, 6906] ++ [6963]
  rw [squareSumsIn_append, squareSumsFrom6850]
  exact congrArg (_ ++ ·) squareSumsFrom6914

def greedyGoodSumsLRLRRLRR : List ℕ := [7098] ++ [7106, 7128, 7136, 7168]
theorem greedyGoodSumsLRLRRLRRVerified : squareSumsIn 7042 128 = greedyGoodSumsLRLRRLRR := by
  change squareSumsIn 7042 (64+64) = [7098] ++ [7106, 7128, 7136, 7168]
  rw [squareSumsIn_append, squareSumsFrom7042]
  exact congrArg (_ ++ ·) squareSumsFrom7106

def greedyGoodSumsLRLRRLR : List ℕ := [7003, 7024] ++ greedyGoodSumsLRLRRLRR
theorem greedyGoodSumsLRLRRLRVerified : squareSumsIn 6978 192 = greedyGoodSumsLRLRRLR := by
  change squareSumsIn 6978 (64+128) = [7003, 7024] ++ greedyGoodSumsLRLRRLRR
  rw [squareSumsIn_append, squareSumsFrom6978]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRLRRVerified

def greedyGoodSumsLRLRRL : List ℕ := greedyGoodSumsLRLRRLL ++ greedyGoodSumsLRLRRLR
theorem greedyGoodSumsLRLRRLVerified : squareSumsIn 6850 320 = greedyGoodSumsLRLRRL := by
  change squareSumsIn 6850 (128+192) = greedyGoodSumsLRLRRLL ++ greedyGoodSumsLRLRRLR
  rw [squareSumsIn_append, greedyGoodSumsLRLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRLRVerified

def greedyGoodSumsLRLRRRL : List ℕ := [7195] ++ [7250, 7254]
theorem greedyGoodSumsLRLRRRLVerified : squareSumsIn 7170 128 = greedyGoodSumsLRLRRRL := by
  change squareSumsIn 7170 (64+64) = [7195] ++ [7250, 7254]
  rw [squareSumsIn_append, squareSumsFrom7170]
  exact congrArg (_ ++ ·) squareSumsFrom7234

def greedyGoodSumsLRLRRRRR : List ℕ := [7375, 7388] ++ [7438]
theorem greedyGoodSumsLRLRRRRRVerified : squareSumsIn 7362 128 = greedyGoodSumsLRLRRRRR := by
  change squareSumsIn 7362 (64+64) = [7375, 7388] ++ [7438]
  rw [squareSumsIn_append, squareSumsFrom7362]
  exact congrArg (_ ++ ·) squareSumsFrom7426

def greedyGoodSumsLRLRRRR : List ℕ := [7314, 7319] ++ greedyGoodSumsLRLRRRRR
theorem greedyGoodSumsLRLRRRRVerified : squareSumsIn 7298 192 = greedyGoodSumsLRLRRRR := by
  change squareSumsIn 7298 (64+128) = [7314, 7319] ++ greedyGoodSumsLRLRRRRR
  rw [squareSumsIn_append, squareSumsFrom7298]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRRRRVerified

def greedyGoodSumsLRLRRR : List ℕ := greedyGoodSumsLRLRRRL ++ greedyGoodSumsLRLRRRR
theorem greedyGoodSumsLRLRRRVerified : squareSumsIn 7170 320 = greedyGoodSumsLRLRRR := by
  change squareSumsIn 7170 (128+192) = greedyGoodSumsLRLRRRL ++ greedyGoodSumsLRLRRRR
  rw [squareSumsIn_append, greedyGoodSumsLRLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRRRVerified

def greedyGoodSumsLRLRR : List ℕ := greedyGoodSumsLRLRRL ++ greedyGoodSumsLRLRRR
theorem greedyGoodSumsLRLRRVerified : squareSumsIn 6850 640 = greedyGoodSumsLRLRR := by
  change squareSumsIn 6850 (320+320) = greedyGoodSumsLRLRRL ++ greedyGoodSumsLRLRRR
  rw [squareSumsIn_append, greedyGoodSumsLRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRRVerified

def greedyGoodSumsLRLR : List ℕ := greedyGoodSumsLRLRL ++ greedyGoodSumsLRLRR
theorem greedyGoodSumsLRLRVerified : squareSumsIn 6210 1280 = greedyGoodSumsLRLR := by
  change squareSumsIn 6210 (640+640) = greedyGoodSumsLRLRL ++ greedyGoodSumsLRLRR
  rw [squareSumsIn_append, greedyGoodSumsLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRRVerified

def greedyGoodSumsLRL : List ℕ := greedyGoodSumsLRLL ++ greedyGoodSumsLRLR
theorem greedyGoodSumsLRLVerified : squareSumsIn 4994 2496 = greedyGoodSumsLRL := by
  change squareSumsIn 4994 (1216+1280) = greedyGoodSumsLRLL ++ greedyGoodSumsLRLR
  rw [squareSumsIn_append, greedyGoodSumsLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRLRVerified

def greedyGoodSumsLRRLLLL : List ℕ := [7490, 7506, 7540] ++ [7599]
theorem greedyGoodSumsLRRLLLLVerified : squareSumsIn 7490 128 = greedyGoodSumsLRRLLLL := by
  change squareSumsIn 7490 (64+64) = [7490, 7506, 7540] ++ [7599]
  rw [squareSumsIn_append, squareSumsFrom7490]
  exact congrArg (_ ++ ·) squareSumsFrom7554

def greedyGoodSumsLRRLLLRR : List ℕ := [7700, 7743] ++ [7746]
theorem greedyGoodSumsLRRLLLRRVerified : squareSumsIn 7682 128 = greedyGoodSumsLRRLLLRR := by
  change squareSumsIn 7682 (64+64) = [7700, 7743] ++ [7746]
  rw [squareSumsIn_append, squareSumsFrom7682]
  exact congrArg (_ ++ ·) squareSumsFrom7746

def greedyGoodSumsLRRLLLR : List ℕ := [7644] ++ greedyGoodSumsLRRLLLRR
theorem greedyGoodSumsLRRLLLRVerified : squareSumsIn 7618 192 = greedyGoodSumsLRRLLLR := by
  change squareSumsIn 7618 (64+128) = [7644] ++ greedyGoodSumsLRRLLLRR
  rw [squareSumsIn_append, squareSumsFrom7618]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLLLRRVerified

def greedyGoodSumsLRRLLL : List ℕ := greedyGoodSumsLRRLLLL ++ greedyGoodSumsLRRLLLR
theorem greedyGoodSumsLRRLLLVerified : squareSumsIn 7490 320 = greedyGoodSumsLRRLLL := by
  change squareSumsIn 7490 (128+192) = greedyGoodSumsLRRLLLL ++ greedyGoodSumsLRRLLLR
  rw [squareSumsIn_append, greedyGoodSumsLRRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLLLRVerified

def greedyGoodSumsLRRLLRL : List ℕ := [7815, 7857] ++ [7930, 7931, 7934]
theorem greedyGoodSumsLRRLLRLVerified : squareSumsIn 7810 128 = greedyGoodSumsLRRLLRL := by
  change squareSumsIn 7810 (64+64) = [7815, 7857] ++ [7930, 7931, 7934]
  rw [squareSumsIn_append, squareSumsFrom7810]
  exact congrArg (_ ++ ·) squareSumsFrom7874

def greedyGoodSumsLRRLLRRR : List ℕ := [8034] ++ [8083, 8096]
theorem greedyGoodSumsLRRLLRRRVerified : squareSumsIn 8002 128 = greedyGoodSumsLRRLLRRR := by
  change squareSumsIn 8002 (64+64) = [8034] ++ [8083, 8096]
  rw [squareSumsIn_append, squareSumsFrom8002]
  exact congrArg (_ ++ ·) squareSumsFrom8066

def greedyGoodSumsLRRLLRR : List ℕ := [7939, 7980, 7986] ++ greedyGoodSumsLRRLLRRR
theorem greedyGoodSumsLRRLLRRVerified : squareSumsIn 7938 192 = greedyGoodSumsLRRLLRR := by
  change squareSumsIn 7938 (64+128) = [7939, 7980, 7986] ++ greedyGoodSumsLRRLLRRR
  rw [squareSumsIn_append, squareSumsFrom7938]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLLRRRVerified

def greedyGoodSumsLRRLLR : List ℕ := greedyGoodSumsLRRLLRL ++ greedyGoodSumsLRRLLRR
theorem greedyGoodSumsLRRLLRVerified : squareSumsIn 7810 320 = greedyGoodSumsLRRLLR := by
  change squareSumsIn 7810 (128+192) = greedyGoodSumsLRRLLRL ++ greedyGoodSumsLRRLLRR
  rw [squareSumsIn_append, greedyGoodSumsLRRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLLRRVerified

def greedyGoodSumsLRRLL : List ℕ := greedyGoodSumsLRRLLL ++ greedyGoodSumsLRRLLR
theorem greedyGoodSumsLRRLLVerified : squareSumsIn 7490 640 = greedyGoodSumsLRRLL := by
  change squareSumsIn 7490 (320+320) = greedyGoodSumsLRRLLL ++ greedyGoodSumsLRRLLR
  rw [squareSumsIn_append, greedyGoodSumsLRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLLRVerified

def greedyGoodSumsLRRLRLL : List ℕ := [8178] ++ []
theorem greedyGoodSumsLRRLRLLVerified : squareSumsIn 8130 128 = greedyGoodSumsLRRLRLL := by
  change squareSumsIn 8130 (64+64) = [8178] ++ []
  rw [squareSumsIn_append, squareSumsFrom8130]
  exact congrArg (_ ++ ·) squareSumsFrom8194

def greedyGoodSumsLRRLRLRR : List ℕ := [8385] ++ [8410, 8415, 8448]
theorem greedyGoodSumsLRRLRLRRVerified : squareSumsIn 8322 128 = greedyGoodSumsLRRLRLRR := by
  change squareSumsIn 8322 (64+64) = [8385] ++ [8410, 8415, 8448]
  rw [squareSumsIn_append, squareSumsFrom8322]
  exact congrArg (_ ++ ·) squareSumsFrom8386

def greedyGoodSumsLRRLRLR : List ℕ := [8282, 8308] ++ greedyGoodSumsLRRLRLRR
theorem greedyGoodSumsLRRLRLRVerified : squareSumsIn 8258 192 = greedyGoodSumsLRRLRLR := by
  change squareSumsIn 8258 (64+128) = [8282, 8308] ++ greedyGoodSumsLRRLRLRR
  rw [squareSumsIn_append, squareSumsFrom8258]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRLRRVerified

def greedyGoodSumsLRRLRL : List ℕ := greedyGoodSumsLRRLRLL ++ greedyGoodSumsLRRLRLR
theorem greedyGoodSumsLRRLRLVerified : squareSumsIn 8130 320 = greedyGoodSumsLRRLRL := by
  change squareSumsIn 8130 (128+192) = greedyGoodSumsLRRLRLL ++ greedyGoodSumsLRRLRLR
  rw [squareSumsIn_append, greedyGoodSumsLRRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRLRVerified

def greedyGoodSumsLRRLRRL : List ℕ := [8464, 8470, 8475, 8496, 8503] ++ [8520]
theorem greedyGoodSumsLRRLRRLVerified : squareSumsIn 8450 128 = greedyGoodSumsLRRLRRL := by
  change squareSumsIn 8450 (64+64) = [8464, 8470, 8475, 8496, 8503] ++ [8520]
  rw [squareSumsIn_append, squareSumsFrom8450]
  exact congrArg (_ ++ ·) squareSumsFrom8514

def greedyGoodSumsLRRLRRRR : List ℕ := [8696] ++ [8712, 8736, 8740]
theorem greedyGoodSumsLRRLRRRRVerified : squareSumsIn 8642 128 = greedyGoodSumsLRRLRRRR := by
  change squareSumsIn 8642 (64+64) = [8696] ++ [8712, 8736, 8740]
  rw [squareSumsIn_append, squareSumsFrom8642]
  exact congrArg (_ ++ ·) squareSumsFrom8706

def greedyGoodSumsLRRLRRR : List ℕ := [8622, 8634] ++ greedyGoodSumsLRRLRRRR
theorem greedyGoodSumsLRRLRRRVerified : squareSumsIn 8578 192 = greedyGoodSumsLRRLRRR := by
  change squareSumsIn 8578 (64+128) = [8622, 8634] ++ greedyGoodSumsLRRLRRRR
  rw [squareSumsIn_append, squareSumsFrom8578]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRRRRVerified

def greedyGoodSumsLRRLRR : List ℕ := greedyGoodSumsLRRLRRL ++ greedyGoodSumsLRRLRRR
theorem greedyGoodSumsLRRLRRVerified : squareSumsIn 8450 320 = greedyGoodSumsLRRLRR := by
  change squareSumsIn 8450 (128+192) = greedyGoodSumsLRRLRRL ++ greedyGoodSumsLRRLRRR
  rw [squareSumsIn_append, greedyGoodSumsLRRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRRRVerified

def greedyGoodSumsLRRLR : List ℕ := greedyGoodSumsLRRLRL ++ greedyGoodSumsLRRLRR
theorem greedyGoodSumsLRRLRVerified : squareSumsIn 8130 640 = greedyGoodSumsLRRLR := by
  change squareSumsIn 8130 (320+320) = greedyGoodSumsLRRLRL ++ greedyGoodSumsLRRLRR
  rw [squareSumsIn_append, greedyGoodSumsLRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRRVerified

def greedyGoodSumsLRRL : List ℕ := greedyGoodSumsLRRLL ++ greedyGoodSumsLRRLR
theorem greedyGoodSumsLRRLVerified : squareSumsIn 7490 1280 = greedyGoodSumsLRRL := by
  change squareSumsIn 7490 (640+640) = greedyGoodSumsLRRLL ++ greedyGoodSumsLRRLR
  rw [squareSumsIn_append, greedyGoodSumsLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRLRVerified

def greedyGoodSumsLRRRLLL : List ℕ := [8795, 8828] ++ [8836]
theorem greedyGoodSumsLRRRLLLVerified : squareSumsIn 8770 128 = greedyGoodSumsLRRRLLL := by
  change squareSumsIn 8770 (64+64) = [8795, 8828] ++ [8836]
  rw [squareSumsIn_append, squareSumsFrom8770]
  exact congrArg (_ ++ ·) squareSumsFrom8834

def greedyGoodSumsLRRRLLRR : List ℕ := [9023] ++ [9028, 9036, 9051, 9065, 9083]
theorem greedyGoodSumsLRRRLLRRVerified : squareSumsIn 8962 128 = greedyGoodSumsLRRRLLRR := by
  change squareSumsIn 8962 (64+64) = [9023] ++ [9028, 9036, 9051, 9065, 9083]
  rw [squareSumsIn_append, squareSumsFrom8962]
  exact congrArg (_ ++ ·) squareSumsFrom9026

def greedyGoodSumsLRRRLLR : List ℕ := [8928, 8932] ++ greedyGoodSumsLRRRLLRR
theorem greedyGoodSumsLRRRLLRVerified : squareSumsIn 8898 192 = greedyGoodSumsLRRRLLR := by
  change squareSumsIn 8898 (64+128) = [8928, 8932] ++ greedyGoodSumsLRRRLLRR
  rw [squareSumsIn_append, squareSumsFrom8898]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRLLRRVerified

def greedyGoodSumsLRRRLL : List ℕ := greedyGoodSumsLRRRLLL ++ greedyGoodSumsLRRRLLR
theorem greedyGoodSumsLRRRLLVerified : squareSumsIn 8770 320 = greedyGoodSumsLRRRLL := by
  change squareSumsIn 8770 (128+192) = greedyGoodSumsLRRRLLL ++ greedyGoodSumsLRRRLLR
  rw [squareSumsIn_append, greedyGoodSumsLRRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRLLRVerified

def greedyGoodSumsLRRRLRL : List ℕ := [] ++ [9156, 9168, 9189, 9191, 9215]
theorem greedyGoodSumsLRRRLRLVerified : squareSumsIn 9090 128 = greedyGoodSumsLRRRLRL := by
  change squareSumsIn 9090 (64+64) = [] ++ [9156, 9168, 9189, 9191, 9215]
  rw [squareSumsIn_append, squareSumsFrom9090]
  exact congrArg (_ ++ ·) squareSumsFrom9154

def greedyGoodSumsLRRRLRRR : List ℕ := [9324, 9331, 9333] ++ [9379, 9380, 9394]
theorem greedyGoodSumsLRRRLRRRVerified : squareSumsIn 9282 128 = greedyGoodSumsLRRRLRRR := by
  change squareSumsIn 9282 (64+64) = [9324, 9331, 9333] ++ [9379, 9380, 9394]
  rw [squareSumsIn_append, squareSumsFrom9282]
  exact congrArg (_ ++ ·) squareSumsFrom9346

def greedyGoodSumsLRRRLRR : List ℕ := [9225, 9255, 9280] ++ greedyGoodSumsLRRRLRRR
theorem greedyGoodSumsLRRRLRRVerified : squareSumsIn 9218 192 = greedyGoodSumsLRRRLRR := by
  change squareSumsIn 9218 (64+128) = [9225, 9255, 9280] ++ greedyGoodSumsLRRRLRRR
  rw [squareSumsIn_append, squareSumsFrom9218]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRLRRRVerified

def greedyGoodSumsLRRRLR : List ℕ := greedyGoodSumsLRRRLRL ++ greedyGoodSumsLRRRLRR
theorem greedyGoodSumsLRRRLRVerified : squareSumsIn 9090 320 = greedyGoodSumsLRRRLR := by
  change squareSumsIn 9090 (128+192) = greedyGoodSumsLRRRLRL ++ greedyGoodSumsLRRRLRR
  rw [squareSumsIn_append, greedyGoodSumsLRRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRLRRVerified

def greedyGoodSumsLRRRL : List ℕ := greedyGoodSumsLRRRLL ++ greedyGoodSumsLRRRLR
theorem greedyGoodSumsLRRRLVerified : squareSumsIn 8770 640 = greedyGoodSumsLRRRL := by
  change squareSumsIn 8770 (320+320) = greedyGoodSumsLRRRLL ++ greedyGoodSumsLRRRLR
  rw [squareSumsIn_append, greedyGoodSumsLRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRLRVerified

def greedyGoodSumsLRRRRLL : List ℕ := [9412, 9434] ++ [9477, 9504, 9518, 9523]
theorem greedyGoodSumsLRRRRLLVerified : squareSumsIn 9410 128 = greedyGoodSumsLRRRRLL := by
  change squareSumsIn 9410 (64+64) = [9412, 9434] ++ [9477, 9504, 9518, 9523]
  rw [squareSumsIn_append, squareSumsFrom9410]
  exact congrArg (_ ++ ·) squareSumsFrom9474

def greedyGoodSumsLRRRRLRR : List ℕ := [9604, 9655] ++ [9672, 9695]
theorem greedyGoodSumsLRRRRLRRVerified : squareSumsIn 9602 128 = greedyGoodSumsLRRRRLRR := by
  change squareSumsIn 9602 (64+64) = [9604, 9655] ++ [9672, 9695]
  rw [squareSumsIn_append, squareSumsFrom9602]
  exact congrArg (_ ++ ·) squareSumsFrom9666

def greedyGoodSumsLRRRRLR : List ℕ := [9558, 9596] ++ greedyGoodSumsLRRRRLRR
theorem greedyGoodSumsLRRRRLRVerified : squareSumsIn 9538 192 = greedyGoodSumsLRRRRLR := by
  change squareSumsIn 9538 (64+128) = [9558, 9596] ++ greedyGoodSumsLRRRRLRR
  rw [squareSumsIn_append, squareSumsFrom9538]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRLRRVerified

def greedyGoodSumsLRRRRL : List ℕ := greedyGoodSumsLRRRRLL ++ greedyGoodSumsLRRRRLR
theorem greedyGoodSumsLRRRRLVerified : squareSumsIn 9410 320 = greedyGoodSumsLRRRRL := by
  change squareSumsIn 9410 (128+192) = greedyGoodSumsLRRRRLL ++ greedyGoodSumsLRRRRLR
  rw [squareSumsIn_append, greedyGoodSumsLRRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRLRVerified

def greedyGoodSumsLRRRRRL : List ℕ := [9784] ++ [9794, 9815, 9828, 9855]
theorem greedyGoodSumsLRRRRRLVerified : squareSumsIn 9730 128 = greedyGoodSumsLRRRRRL := by
  change squareSumsIn 9730 (64+64) = [9784] ++ [9794, 9815, 9828, 9855]
  rw [squareSumsIn_append, squareSumsFrom9730]
  exact congrArg (_ ++ ·) squareSumsFrom9794

def greedyGoodSumsLRRRRRRR : List ℕ := [9933, 9947] ++ [10008, 10011, 10044]
theorem greedyGoodSumsLRRRRRRRVerified : squareSumsIn 9922 128 = greedyGoodSumsLRRRRRRR := by
  change squareSumsIn 9922 (64+64) = [9933, 9947] ++ [10008, 10011, 10044]
  rw [squareSumsIn_append, squareSumsFrom9922]
  exact congrArg (_ ++ ·) squareSumsFrom9986

def greedyGoodSumsLRRRRRR : List ℕ := [9870, 9911] ++ greedyGoodSumsLRRRRRRR
theorem greedyGoodSumsLRRRRRRVerified : squareSumsIn 9858 192 = greedyGoodSumsLRRRRRR := by
  change squareSumsIn 9858 (64+128) = [9870, 9911] ++ greedyGoodSumsLRRRRRRR
  rw [squareSumsIn_append, squareSumsFrom9858]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRRRRVerified

def greedyGoodSumsLRRRRR : List ℕ := greedyGoodSumsLRRRRRL ++ greedyGoodSumsLRRRRRR
theorem greedyGoodSumsLRRRRRVerified : squareSumsIn 9730 320 = greedyGoodSumsLRRRRR := by
  change squareSumsIn 9730 (128+192) = greedyGoodSumsLRRRRRL ++ greedyGoodSumsLRRRRRR
  rw [squareSumsIn_append, greedyGoodSumsLRRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRRRVerified

def greedyGoodSumsLRRRR : List ℕ := greedyGoodSumsLRRRRL ++ greedyGoodSumsLRRRRR
theorem greedyGoodSumsLRRRRVerified : squareSumsIn 9410 640 = greedyGoodSumsLRRRR := by
  change squareSumsIn 9410 (320+320) = greedyGoodSumsLRRRRL ++ greedyGoodSumsLRRRRR
  rw [squareSumsIn_append, greedyGoodSumsLRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRRVerified

def greedyGoodSumsLRRR : List ℕ := greedyGoodSumsLRRRL ++ greedyGoodSumsLRRRR
theorem greedyGoodSumsLRRRVerified : squareSumsIn 8770 1280 = greedyGoodSumsLRRR := by
  change squareSumsIn 8770 (640+640) = greedyGoodSumsLRRRL ++ greedyGoodSumsLRRRR
  rw [squareSumsIn_append, greedyGoodSumsLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRRVerified

def greedyGoodSumsLRR : List ℕ := greedyGoodSumsLRRL ++ greedyGoodSumsLRRR
theorem greedyGoodSumsLRRVerified : squareSumsIn 7490 2560 = greedyGoodSumsLRR := by
  change squareSumsIn 7490 (1280+1280) = greedyGoodSumsLRRL ++ greedyGoodSumsLRRR
  rw [squareSumsIn_append, greedyGoodSumsLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRRVerified

def greedyGoodSumsLR : List ℕ := greedyGoodSumsLRL ++ greedyGoodSumsLRR
theorem greedyGoodSumsLRVerified : squareSumsIn 4994 5056 = greedyGoodSumsLR := by
  change squareSumsIn 4994 (2496+2560) = greedyGoodSumsLRL ++ greedyGoodSumsLRR
  rw [squareSumsIn_append, greedyGoodSumsLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRRVerified

def greedyGoodSumsL : List ℕ := greedyGoodSumsLL ++ greedyGoodSumsLR
theorem greedyGoodSumsLVerified : squareSumsIn 2 10048 = greedyGoodSumsL := by
  change squareSumsIn 2 (4992+5056) = greedyGoodSumsLL ++ greedyGoodSumsLR
  rw [squareSumsIn_append, greedyGoodSumsLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsLRVerified

def greedyGoodSumsRLLLLLL : List ℕ := [10075, 10078, 10083, 10089, 10106, 10112] ++ []
theorem greedyGoodSumsRLLLLLLVerified : squareSumsIn 10050 128 = greedyGoodSumsRLLLLLL := by
  change squareSumsIn 10050 (64+64) = [10075, 10078, 10083, 10089, 10106, 10112] ++ []
  rw [squareSumsIn_append, squareSumsFrom10050]
  exact congrArg (_ ++ ·) squareSumsFrom10114

def greedyGoodSumsRLLLLLR : List ℕ := [] ++ [10278]
theorem greedyGoodSumsRLLLLLRVerified : squareSumsIn 10178 128 = greedyGoodSumsRLLLLLR := by
  change squareSumsIn 10178 (64+64) = [] ++ [10278]
  rw [squareSumsIn_append, squareSumsFrom10178]
  exact congrArg (_ ++ ·) squareSumsFrom10242

def greedyGoodSumsRLLLLL : List ℕ := greedyGoodSumsRLLLLLL ++ greedyGoodSumsRLLLLLR
theorem greedyGoodSumsRLLLLLVerified : squareSumsIn 10050 256 = greedyGoodSumsRLLLLL := by
  change squareSumsIn 10050 (128+128) = greedyGoodSumsRLLLLLL ++ greedyGoodSumsRLLLLLR
  rw [squareSumsIn_append, greedyGoodSumsRLLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLLLRVerified

def greedyGoodSumsRLLLLRL : List ℕ := [10314] ++ [10377]
theorem greedyGoodSumsRLLLLRLVerified : squareSumsIn 10306 128 = greedyGoodSumsRLLLLRL := by
  change squareSumsIn 10306 (64+64) = [10314] ++ [10377]
  rw [squareSumsIn_append, squareSumsFrom10306]
  exact congrArg (_ ++ ·) squareSumsFrom10370

def greedyGoodSumsRLLLLRRR : List ℕ := [10545, 10554, 10555] ++ [10583, 10593, 10603]
theorem greedyGoodSumsRLLLLRRRVerified : squareSumsIn 10498 128 = greedyGoodSumsRLLLLRRR := by
  change squareSumsIn 10498 (64+64) = [10545, 10554, 10555] ++ [10583, 10593, 10603]
  rw [squareSumsIn_append, squareSumsFrom10498]
  exact congrArg (_ ++ ·) squareSumsFrom10562

def greedyGoodSumsRLLLLRR : List ℕ := [10437] ++ greedyGoodSumsRLLLLRRR
theorem greedyGoodSumsRLLLLRRVerified : squareSumsIn 10434 192 = greedyGoodSumsRLLLLRR := by
  change squareSumsIn 10434 (64+128) = [10437] ++ greedyGoodSumsRLLLLRRR
  rw [squareSumsIn_append, squareSumsFrom10434]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLLRRRVerified

def greedyGoodSumsRLLLLR : List ℕ := greedyGoodSumsRLLLLRL ++ greedyGoodSumsRLLLLRR
theorem greedyGoodSumsRLLLLRVerified : squareSumsIn 10306 320 = greedyGoodSumsRLLLLR := by
  change squareSumsIn 10306 (128+192) = greedyGoodSumsRLLLLRL ++ greedyGoodSumsRLLLLRR
  rw [squareSumsIn_append, greedyGoodSumsRLLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLLRRVerified

def greedyGoodSumsRLLLL : List ℕ := greedyGoodSumsRLLLLL ++ greedyGoodSumsRLLLLR
theorem greedyGoodSumsRLLLLVerified : squareSumsIn 10050 576 = greedyGoodSumsRLLLL := by
  change squareSumsIn 10050 (256+320) = greedyGoodSumsRLLLLL ++ greedyGoodSumsRLLLLR
  rw [squareSumsIn_append, greedyGoodSumsRLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLLRVerified

def greedyGoodSumsRLLLRLL : List ℕ := [10650, 10688] ++ [10692, 10719, 10738]
theorem greedyGoodSumsRLLLRLLVerified : squareSumsIn 10626 128 = greedyGoodSumsRLLLRLL := by
  change squareSumsIn 10626 (64+64) = [10650, 10688] ++ [10692, 10719, 10738]
  rw [squareSumsIn_append, squareSumsFrom10626]
  exact congrArg (_ ++ ·) squareSumsFrom10690

def greedyGoodSumsRLLLRLRR : List ℕ := [10878] ++ [10936]
theorem greedyGoodSumsRLLLRLRRVerified : squareSumsIn 10818 128 = greedyGoodSumsRLLLRLRR := by
  change squareSumsIn 10818 (64+64) = [10878] ++ [10936]
  rw [squareSumsIn_append, squareSumsFrom10818]
  exact congrArg (_ ++ ·) squareSumsFrom10882

def greedyGoodSumsRLLLRLR : List ℕ := [10769, 10780] ++ greedyGoodSumsRLLLRLRR
theorem greedyGoodSumsRLLLRLRVerified : squareSumsIn 10754 192 = greedyGoodSumsRLLLRLR := by
  change squareSumsIn 10754 (64+128) = [10769, 10780] ++ greedyGoodSumsRLLLRLRR
  rw [squareSumsIn_append, squareSumsFrom10754]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRLRRVerified

def greedyGoodSumsRLLLRL : List ℕ := greedyGoodSumsRLLLRLL ++ greedyGoodSumsRLLLRLR
theorem greedyGoodSumsRLLLRLVerified : squareSumsIn 10626 320 = greedyGoodSumsRLLLRL := by
  change squareSumsIn 10626 (128+192) = greedyGoodSumsRLLLRLL ++ greedyGoodSumsRLLLRLR
  rw [squareSumsIn_append, greedyGoodSumsRLLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRLRVerified

def greedyGoodSumsRLLLRRL : List ℕ := [10948, 10960, 10976] ++ [11058]
theorem greedyGoodSumsRLLLRRLVerified : squareSumsIn 10946 128 = greedyGoodSumsRLLLRRL := by
  change squareSumsIn 10946 (64+64) = [10948, 10960, 10976] ++ [11058]
  rw [squareSumsIn_append, squareSumsFrom10946]
  exact congrArg (_ ++ ·) squareSumsFrom11010

def greedyGoodSumsRLLLRRRR : List ℕ := [11143, 11163, 11193] ++ [11203, 11246]
theorem greedyGoodSumsRLLLRRRRVerified : squareSumsIn 11138 128 = greedyGoodSumsRLLLRRRR := by
  change squareSumsIn 11138 (64+64) = [11143, 11163, 11193] ++ [11203, 11246]
  rw [squareSumsIn_append, squareSumsFrom11138]
  exact congrArg (_ ++ ·) squareSumsFrom11202

def greedyGoodSumsRLLLRRR : List ℕ := [11132] ++ greedyGoodSumsRLLLRRRR
theorem greedyGoodSumsRLLLRRRVerified : squareSumsIn 11074 192 = greedyGoodSumsRLLLRRR := by
  change squareSumsIn 11074 (64+128) = [11132] ++ greedyGoodSumsRLLLRRRR
  rw [squareSumsIn_append, squareSumsFrom11074]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRRRRVerified

def greedyGoodSumsRLLLRR : List ℕ := greedyGoodSumsRLLLRRL ++ greedyGoodSumsRLLLRRR
theorem greedyGoodSumsRLLLRRVerified : squareSumsIn 10946 320 = greedyGoodSumsRLLLRR := by
  change squareSumsIn 10946 (128+192) = greedyGoodSumsRLLLRRL ++ greedyGoodSumsRLLLRRR
  rw [squareSumsIn_append, greedyGoodSumsRLLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRRRVerified

def greedyGoodSumsRLLLR : List ℕ := greedyGoodSumsRLLLRL ++ greedyGoodSumsRLLLRR
theorem greedyGoodSumsRLLLRVerified : squareSumsIn 10626 640 = greedyGoodSumsRLLLR := by
  change squareSumsIn 10626 (320+320) = greedyGoodSumsRLLLRL ++ greedyGoodSumsRLLLRR
  rw [squareSumsIn_append, greedyGoodSumsRLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRRVerified

def greedyGoodSumsRLLL : List ℕ := greedyGoodSumsRLLLL ++ greedyGoodSumsRLLLR
theorem greedyGoodSumsRLLLVerified : squareSumsIn 10050 1216 = greedyGoodSumsRLLL := by
  change squareSumsIn 10050 (576+640) = greedyGoodSumsRLLLL ++ greedyGoodSumsRLLLR
  rw [squareSumsIn_append, greedyGoodSumsRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLLRVerified

def greedyGoodSumsRLLRLLL : List ℕ := [11328] ++ [11330, 11375, 11380]
theorem greedyGoodSumsRLLRLLLVerified : squareSumsIn 11266 128 = greedyGoodSumsRLLRLLL := by
  change squareSumsIn 11266 (64+64) = [11328] ++ [11330, 11375, 11380]
  rw [squareSumsIn_append, squareSumsFrom11266]
  exact congrArg (_ ++ ·) squareSumsFrom11330

def greedyGoodSumsRLLRLLRR : List ℕ := [11466, 11475, 11488, 11496] ++ [11528, 11531, 11532, 11543]
theorem greedyGoodSumsRLLRLLRRVerified : squareSumsIn 11458 128 = greedyGoodSumsRLLRLLRR := by
  change squareSumsIn 11458 (64+64) = [11466, 11475, 11488, 11496] ++ [11528, 11531, 11532, 11543]
  rw [squareSumsIn_append, squareSumsFrom11458]
  exact congrArg (_ ++ ·) squareSumsFrom11522

def greedyGoodSumsRLLRLLR : List ℕ := [11451] ++ greedyGoodSumsRLLRLLRR
theorem greedyGoodSumsRLLRLLRVerified : squareSumsIn 11394 192 = greedyGoodSumsRLLRLLR := by
  change squareSumsIn 11394 (64+128) = [11451] ++ greedyGoodSumsRLLRLLRR
  rw [squareSumsIn_append, squareSumsFrom11394]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRLLRRVerified

def greedyGoodSumsRLLRLL : List ℕ := greedyGoodSumsRLLRLLL ++ greedyGoodSumsRLLRLLR
theorem greedyGoodSumsRLLRLLVerified : squareSumsIn 11266 320 = greedyGoodSumsRLLRLL := by
  change squareSumsIn 11266 (128+192) = greedyGoodSumsRLLRLLL ++ greedyGoodSumsRLLRLLR
  rw [squareSumsIn_append, greedyGoodSumsRLLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRLLRVerified

def greedyGoodSumsRLLRLRL : List ℕ := [11586, 11600, 11603, 11616, 11618, 11623, 11627, 11632, 11634, 11638] ++ []
theorem greedyGoodSumsRLLRLRLVerified : squareSumsIn 11586 128 = greedyGoodSumsRLLRLRL := by
  change squareSumsIn 11586 (64+64) = [11586, 11600, 11603, 11616, 11618, 11623, 11627, 11632, 11634, 11638] ++ []
  rw [squareSumsIn_append, squareSumsFrom11586]
  exact congrArg (_ ++ ·) squareSumsFrom11650

def greedyGoodSumsRLLRLRRR : List ℕ := [11778] ++ [11854, 11891, 11904]
theorem greedyGoodSumsRLLRLRRRVerified : squareSumsIn 11778 128 = greedyGoodSumsRLLRLRRR := by
  change squareSumsIn 11778 (64+64) = [11778] ++ [11854, 11891, 11904]
  rw [squareSumsIn_append, squareSumsFrom11778]
  exact congrArg (_ ++ ·) squareSumsFrom11842

def greedyGoodSumsRLLRLRR : List ℕ := [11776] ++ greedyGoodSumsRLLRLRRR
theorem greedyGoodSumsRLLRLRRVerified : squareSumsIn 11714 192 = greedyGoodSumsRLLRLRR := by
  change squareSumsIn 11714 (64+128) = [11776] ++ greedyGoodSumsRLLRLRRR
  rw [squareSumsIn_append, squareSumsFrom11714]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRLRRRVerified

def greedyGoodSumsRLLRLR : List ℕ := greedyGoodSumsRLLRLRL ++ greedyGoodSumsRLLRLRR
theorem greedyGoodSumsRLLRLRVerified : squareSumsIn 11586 320 = greedyGoodSumsRLLRLR := by
  change squareSumsIn 11586 (128+192) = greedyGoodSumsRLLRLRL ++ greedyGoodSumsRLLRLRR
  rw [squareSumsIn_append, greedyGoodSumsRLLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRLRRVerified

def greedyGoodSumsRLLRL : List ℕ := greedyGoodSumsRLLRLL ++ greedyGoodSumsRLLRLR
theorem greedyGoodSumsRLLRLVerified : squareSumsIn 11266 640 = greedyGoodSumsRLLRL := by
  change squareSumsIn 11266 (320+320) = greedyGoodSumsRLLRLL ++ greedyGoodSumsRLLRLR
  rw [squareSumsIn_append, greedyGoodSumsRLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRLRVerified

def greedyGoodSumsRLLRRLL : List ℕ := [11919] ++ [11970, 11975, 12008, 12012, 12032]
theorem greedyGoodSumsRLLRRLLVerified : squareSumsIn 11906 128 = greedyGoodSumsRLLRRLL := by
  change squareSumsIn 11906 (64+64) = [11919] ++ [11970, 11975, 12008, 12012, 12032]
  rw [squareSumsIn_append, squareSumsFrom11906]
  exact congrArg (_ ++ ·) squareSumsFrom11970

def greedyGoodSumsRLLRRLRR : List ℕ := [] ++ [12215]
theorem greedyGoodSumsRLLRRLRRVerified : squareSumsIn 12098 128 = greedyGoodSumsRLLRRLRR := by
  change squareSumsIn 12098 (64+64) = [] ++ [12215]
  rw [squareSumsIn_append, squareSumsFrom12098]
  exact congrArg (_ ++ ·) squareSumsFrom12162

def greedyGoodSumsRLLRRLR : List ℕ := [12036, 12048, 12083, 12092] ++ greedyGoodSumsRLLRRLRR
theorem greedyGoodSumsRLLRRLRVerified : squareSumsIn 12034 192 = greedyGoodSumsRLLRRLR := by
  change squareSumsIn 12034 (64+128) = [12036, 12048, 12083, 12092] ++ greedyGoodSumsRLLRRLRR
  rw [squareSumsIn_append, squareSumsFrom12034]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRLRRVerified

def greedyGoodSumsRLLRRL : List ℕ := greedyGoodSumsRLLRRLL ++ greedyGoodSumsRLLRRLR
theorem greedyGoodSumsRLLRRLVerified : squareSumsIn 11906 320 = greedyGoodSumsRLLRRL := by
  change squareSumsIn 11906 (128+192) = greedyGoodSumsRLLRRLL ++ greedyGoodSumsRLLRRLR
  rw [squareSumsIn_append, greedyGoodSumsRLLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRLRVerified

def greedyGoodSumsRLLRRRL : List ℕ := [12228, 12279] ++ [12320]
theorem greedyGoodSumsRLLRRRLVerified : squareSumsIn 12226 128 = greedyGoodSumsRLLRRRL := by
  change squareSumsIn 12226 (64+64) = [12228, 12279] ++ [12320]
  rw [squareSumsIn_append, squareSumsFrom12226]
  exact congrArg (_ ++ ·) squareSumsFrom12290

def greedyGoodSumsRLLRRRRR : List ℕ := [12432] ++ [12482, 12532, 12544]
theorem greedyGoodSumsRLLRRRRRVerified : squareSumsIn 12418 128 = greedyGoodSumsRLLRRRRR := by
  change squareSumsIn 12418 (64+64) = [12432] ++ [12482, 12532, 12544]
  rw [squareSumsIn_append, squareSumsFrom12418]
  exact congrArg (_ ++ ·) squareSumsFrom12482

def greedyGoodSumsRLLRRRR : List ℕ := [12386] ++ greedyGoodSumsRLLRRRRR
theorem greedyGoodSumsRLLRRRRVerified : squareSumsIn 12354 192 = greedyGoodSumsRLLRRRR := by
  change squareSumsIn 12354 (64+128) = [12386] ++ greedyGoodSumsRLLRRRRR
  rw [squareSumsIn_append, squareSumsFrom12354]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRRRRVerified

def greedyGoodSumsRLLRRR : List ℕ := greedyGoodSumsRLLRRRL ++ greedyGoodSumsRLLRRRR
theorem greedyGoodSumsRLLRRRVerified : squareSumsIn 12226 320 = greedyGoodSumsRLLRRR := by
  change squareSumsIn 12226 (128+192) = greedyGoodSumsRLLRRRL ++ greedyGoodSumsRLLRRRR
  rw [squareSumsIn_append, greedyGoodSumsRLLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRRRVerified

def greedyGoodSumsRLLRR : List ℕ := greedyGoodSumsRLLRRL ++ greedyGoodSumsRLLRRR
theorem greedyGoodSumsRLLRRVerified : squareSumsIn 11906 640 = greedyGoodSumsRLLRR := by
  change squareSumsIn 11906 (320+320) = greedyGoodSumsRLLRRL ++ greedyGoodSumsRLLRRR
  rw [squareSumsIn_append, greedyGoodSumsRLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRRVerified

def greedyGoodSumsRLLR : List ℕ := greedyGoodSumsRLLRL ++ greedyGoodSumsRLLRR
theorem greedyGoodSumsRLLRVerified : squareSumsIn 11266 1280 = greedyGoodSumsRLLR := by
  change squareSumsIn 11266 (640+640) = greedyGoodSumsRLLRL ++ greedyGoodSumsRLLRR
  rw [squareSumsIn_append, greedyGoodSumsRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRRVerified

def greedyGoodSumsRLL : List ℕ := greedyGoodSumsRLLL ++ greedyGoodSumsRLLR
theorem greedyGoodSumsRLLVerified : squareSumsIn 10050 2496 = greedyGoodSumsRLL := by
  change squareSumsIn 10050 (1216+1280) = greedyGoodSumsRLLL ++ greedyGoodSumsRLLR
  rw [squareSumsIn_append, greedyGoodSumsRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLLRVerified

def greedyGoodSumsRLRLLLL : List ℕ := [] ++ [12645, 12666, 12672]
theorem greedyGoodSumsRLRLLLLVerified : squareSumsIn 12546 128 = greedyGoodSumsRLRLLLL := by
  change squareSumsIn 12546 (64+64) = [] ++ [12645, 12666, 12672]
  rw [squareSumsIn_append, squareSumsFrom12546]
  exact congrArg (_ ++ ·) squareSumsFrom12610

def greedyGoodSumsRLRLLLRR : List ℕ := [12744, 12780] ++ []
theorem greedyGoodSumsRLRLLLRRVerified : squareSumsIn 12738 128 = greedyGoodSumsRLRLLLRR := by
  change squareSumsIn 12738 (64+64) = [12744, 12780] ++ []
  rw [squareSumsIn_append, squareSumsFrom12738]
  exact congrArg (_ ++ ·) squareSumsFrom12802

def greedyGoodSumsRLRLLLR : List ℕ := [12680] ++ greedyGoodSumsRLRLLLRR
theorem greedyGoodSumsRLRLLLRVerified : squareSumsIn 12674 192 = greedyGoodSumsRLRLLLR := by
  change squareSumsIn 12674 (64+128) = [12680] ++ greedyGoodSumsRLRLLLRR
  rw [squareSumsIn_append, squareSumsFrom12674]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLLLRRVerified

def greedyGoodSumsRLRLLL : List ℕ := greedyGoodSumsRLRLLLL ++ greedyGoodSumsRLRLLLR
theorem greedyGoodSumsRLRLLLVerified : squareSumsIn 12546 320 = greedyGoodSumsRLRLLL := by
  change squareSumsIn 12546 (128+192) = greedyGoodSumsRLRLLLL ++ greedyGoodSumsRLRLLLR
  rw [squareSumsIn_append, greedyGoodSumsRLRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLLLRVerified

def greedyGoodSumsRLRLLRL : List ℕ := [12890] ++ [12930, 12986]
theorem greedyGoodSumsRLRLLRLVerified : squareSumsIn 12866 128 = greedyGoodSumsRLRLLRL := by
  change squareSumsIn 12866 (64+64) = [12890] ++ [12930, 12986]
  rw [squareSumsIn_append, squareSumsFrom12866]
  exact congrArg (_ ++ ·) squareSumsFrom12930

def greedyGoodSumsRLRLLRRR : List ℕ := [13068, 13072, 13079, 13104, 13108, 13113] ++ [13130, 13156]
theorem greedyGoodSumsRLRLLRRRVerified : squareSumsIn 13058 128 = greedyGoodSumsRLRLLRRR := by
  change squareSumsIn 13058 (64+64) = [13068, 13072, 13079, 13104, 13108, 13113] ++ [13130, 13156]
  rw [squareSumsIn_append, squareSumsFrom13058]
  exact congrArg (_ ++ ·) squareSumsFrom13122

def greedyGoodSumsRLRLLRR : List ℕ := [13005, 13019] ++ greedyGoodSumsRLRLLRRR
theorem greedyGoodSumsRLRLLRRVerified : squareSumsIn 12994 192 = greedyGoodSumsRLRLLRR := by
  change squareSumsIn 12994 (64+128) = [13005, 13019] ++ greedyGoodSumsRLRLLRRR
  rw [squareSumsIn_append, squareSumsFrom12994]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLLRRRVerified

def greedyGoodSumsRLRLLR : List ℕ := greedyGoodSumsRLRLLRL ++ greedyGoodSumsRLRLLRR
theorem greedyGoodSumsRLRLLRVerified : squareSumsIn 12866 320 = greedyGoodSumsRLRLLR := by
  change squareSumsIn 12866 (128+192) = greedyGoodSumsRLRLLRL ++ greedyGoodSumsRLRLLRR
  rw [squareSumsIn_append, greedyGoodSumsRLRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLLRRVerified

def greedyGoodSumsRLRLL : List ℕ := greedyGoodSumsRLRLLL ++ greedyGoodSumsRLRLLR
theorem greedyGoodSumsRLRLLVerified : squareSumsIn 12546 640 = greedyGoodSumsRLRLL := by
  change squareSumsIn 12546 (320+320) = greedyGoodSumsRLRLLL ++ greedyGoodSumsRLRLLR
  rw [squareSumsIn_append, greedyGoodSumsRLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLLRVerified

def greedyGoodSumsRLRLRLL : List ℕ := [13188, 13209] ++ [13311]
theorem greedyGoodSumsRLRLRLLVerified : squareSumsIn 13186 128 = greedyGoodSumsRLRLRLL := by
  change squareSumsIn 13186 (64+64) = [13188, 13209] ++ [13311]
  rw [squareSumsIn_append, squareSumsFrom13186]
  exact congrArg (_ ++ ·) squareSumsFrom13250

def greedyGoodSumsRLRLRLRR : List ℕ := [13392, 13419, 13424] ++ [13495]
theorem greedyGoodSumsRLRLRLRRVerified : squareSumsIn 13378 128 = greedyGoodSumsRLRLRLRR := by
  change squareSumsIn 13378 (64+64) = [13392, 13419, 13424] ++ [13495]
  rw [squareSumsIn_append, squareSumsFrom13378]
  exact congrArg (_ ++ ·) squareSumsFrom13442

def greedyGoodSumsRLRLRLR : List ℕ := [13330, 13344] ++ greedyGoodSumsRLRLRLRR
theorem greedyGoodSumsRLRLRLRVerified : squareSumsIn 13314 192 = greedyGoodSumsRLRLRLR := by
  change squareSumsIn 13314 (64+128) = [13330, 13344] ++ greedyGoodSumsRLRLRLRR
  rw [squareSumsIn_append, squareSumsFrom13314]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRLRRVerified

def greedyGoodSumsRLRLRL : List ℕ := greedyGoodSumsRLRLRLL ++ greedyGoodSumsRLRLRLR
theorem greedyGoodSumsRLRLRLVerified : squareSumsIn 13186 320 = greedyGoodSumsRLRLRL := by
  change squareSumsIn 13186 (128+192) = greedyGoodSumsRLRLRLL ++ greedyGoodSumsRLRLRLR
  rw [squareSumsIn_append, greedyGoodSumsRLRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRLRVerified

def greedyGoodSumsRLRLRRL : List ℕ := [13554, 13559] ++ [13583]
theorem greedyGoodSumsRLRLRRLVerified : squareSumsIn 13506 128 = greedyGoodSumsRLRLRRL := by
  change squareSumsIn 13506 (64+64) = [13554, 13559] ++ [13583]
  rw [squareSumsIn_append, squareSumsFrom13506]
  exact congrArg (_ ++ ·) squareSumsFrom13570

def greedyGoodSumsRLRLRRRR : List ℕ := [13700, 13704, 13719, 13731, 13734, 13752] ++ [13812]
theorem greedyGoodSumsRLRLRRRRVerified : squareSumsIn 13698 128 = greedyGoodSumsRLRLRRRR := by
  change squareSumsIn 13698 (64+64) = [13700, 13704, 13719, 13731, 13734, 13752] ++ [13812]
  rw [squareSumsIn_append, squareSumsFrom13698]
  exact congrArg (_ ++ ·) squareSumsFrom13762

def greedyGoodSumsRLRLRRR : List ℕ := [13640, 13653, 13684, 13689] ++ greedyGoodSumsRLRLRRRR
theorem greedyGoodSumsRLRLRRRVerified : squareSumsIn 13634 192 = greedyGoodSumsRLRLRRR := by
  change squareSumsIn 13634 (64+128) = [13640, 13653, 13684, 13689] ++ greedyGoodSumsRLRLRRRR
  rw [squareSumsIn_append, squareSumsFrom13634]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRRRRVerified

def greedyGoodSumsRLRLRR : List ℕ := greedyGoodSumsRLRLRRL ++ greedyGoodSumsRLRLRRR
theorem greedyGoodSumsRLRLRRVerified : squareSumsIn 13506 320 = greedyGoodSumsRLRLRR := by
  change squareSumsIn 13506 (128+192) = greedyGoodSumsRLRLRRL ++ greedyGoodSumsRLRLRRR
  rw [squareSumsIn_append, greedyGoodSumsRLRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRRRVerified

def greedyGoodSumsRLRLR : List ℕ := greedyGoodSumsRLRLRL ++ greedyGoodSumsRLRLRR
theorem greedyGoodSumsRLRLRVerified : squareSumsIn 13186 640 = greedyGoodSumsRLRLR := by
  change squareSumsIn 13186 (320+320) = greedyGoodSumsRLRLRL ++ greedyGoodSumsRLRLRR
  rw [squareSumsIn_append, greedyGoodSumsRLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRRVerified

def greedyGoodSumsRLRL : List ℕ := greedyGoodSumsRLRLL ++ greedyGoodSumsRLRLR
theorem greedyGoodSumsRLRLVerified : squareSumsIn 12546 1280 = greedyGoodSumsRLRL := by
  change squareSumsIn 12546 (640+640) = greedyGoodSumsRLRLL ++ greedyGoodSumsRLRLR
  rw [squareSumsIn_append, greedyGoodSumsRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRLRVerified

def greedyGoodSumsRLRRLLL : List ℕ := [13826, 13863, 13871] ++ []
theorem greedyGoodSumsRLRRLLLVerified : squareSumsIn 13826 128 = greedyGoodSumsRLRRLLL := by
  change squareSumsIn 13826 (64+64) = [13826, 13863, 13871] ++ []
  rw [squareSumsIn_append, squareSumsFrom13826]
  exact congrArg (_ ++ ·) squareSumsFrom13890

def greedyGoodSumsRLRRLLRR : List ℕ := [14025, 14048] ++ [14098]
theorem greedyGoodSumsRLRRLLRRVerified : squareSumsIn 14018 128 = greedyGoodSumsRLRRLLRR := by
  change squareSumsIn 14018 (64+64) = [14025, 14048] ++ [14098]
  rw [squareSumsIn_append, squareSumsFrom14018]
  exact congrArg (_ ++ ·) squareSumsFrom14082

def greedyGoodSumsRLRRLLR : List ℕ := [13986] ++ greedyGoodSumsRLRRLLRR
theorem greedyGoodSumsRLRRLLRVerified : squareSumsIn 13954 192 = greedyGoodSumsRLRRLLR := by
  change squareSumsIn 13954 (64+128) = [13986] ++ greedyGoodSumsRLRRLLRR
  rw [squareSumsIn_append, squareSumsFrom13954]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRLLRRVerified

def greedyGoodSumsRLRRLL : List ℕ := greedyGoodSumsRLRRLLL ++ greedyGoodSumsRLRRLLR
theorem greedyGoodSumsRLRRLLVerified : squareSumsIn 13826 320 = greedyGoodSumsRLRRLL := by
  change squareSumsIn 13826 (128+192) = greedyGoodSumsRLRRLLL ++ greedyGoodSumsRLRRLLR
  rw [squareSumsIn_append, greedyGoodSumsRLRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRLLRVerified

def greedyGoodSumsRLRRLRL : List ℕ := [14190, 14196] ++ [14212, 14256, 14272]
theorem greedyGoodSumsRLRRLRLVerified : squareSumsIn 14146 128 = greedyGoodSumsRLRRLRL := by
  change squareSumsIn 14146 (64+64) = [14190, 14196] ++ [14212, 14256, 14272]
  rw [squareSumsIn_append, squareSumsFrom14146]
  exact congrArg (_ ++ ·) squareSumsFrom14210

def greedyGoodSumsRLRRLRRR : List ℕ := [14359, 14363, 14373] ++ [14402]
theorem greedyGoodSumsRLRRLRRRVerified : squareSumsIn 14338 128 = greedyGoodSumsRLRRLRRR := by
  change squareSumsIn 14338 (64+64) = [14359, 14363, 14373] ++ [14402]
  rw [squareSumsIn_append, squareSumsFrom14338]
  exact congrArg (_ ++ ·) squareSumsFrom14402

def greedyGoodSumsRLRRLRR : List ℕ := [14275, 14295, 14336] ++ greedyGoodSumsRLRRLRRR
theorem greedyGoodSumsRLRRLRRVerified : squareSumsIn 14274 192 = greedyGoodSumsRLRRLRR := by
  change squareSumsIn 14274 (64+128) = [14275, 14295, 14336] ++ greedyGoodSumsRLRRLRRR
  rw [squareSumsIn_append, squareSumsFrom14274]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRLRRRVerified

def greedyGoodSumsRLRRLR : List ℕ := greedyGoodSumsRLRRLRL ++ greedyGoodSumsRLRRLRR
theorem greedyGoodSumsRLRRLRVerified : squareSumsIn 14146 320 = greedyGoodSumsRLRRLR := by
  change squareSumsIn 14146 (128+192) = greedyGoodSumsRLRRLRL ++ greedyGoodSumsRLRRLRR
  rw [squareSumsIn_append, greedyGoodSumsRLRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRLRRVerified

def greedyGoodSumsRLRRL : List ℕ := greedyGoodSumsRLRRLL ++ greedyGoodSumsRLRRLR
theorem greedyGoodSumsRLRRLVerified : squareSumsIn 13826 640 = greedyGoodSumsRLRRL := by
  change squareSumsIn 13826 (320+320) = greedyGoodSumsRLRRLL ++ greedyGoodSumsRLRRLR
  rw [squareSumsIn_append, greedyGoodSumsRLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRLRVerified

def greedyGoodSumsRLRRRLL : List ℕ := [14500, 14508] ++ []
theorem greedyGoodSumsRLRRRLLVerified : squareSumsIn 14466 128 = greedyGoodSumsRLRRRLL := by
  change squareSumsIn 14466 (64+64) = [14500, 14508] ++ []
  rw [squareSumsIn_append, squareSumsFrom14466]
  exact congrArg (_ ++ ·) squareSumsFrom14530

def greedyGoodSumsRLRRRLRR : List ℕ := [14658, 14719] ++ [14742, 14770, 14776]
theorem greedyGoodSumsRLRRRLRRVerified : squareSumsIn 14658 128 = greedyGoodSumsRLRRRLRR := by
  change squareSumsIn 14658 (64+64) = [14658, 14719] ++ [14742, 14770, 14776]
  rw [squareSumsIn_append, squareSumsFrom14658]
  exact congrArg (_ ++ ·) squareSumsFrom14722

def greedyGoodSumsRLRRRLR : List ℕ := [14615, 14628] ++ greedyGoodSumsRLRRRLRR
theorem greedyGoodSumsRLRRRLRVerified : squareSumsIn 14594 192 = greedyGoodSumsRLRRRLR := by
  change squareSumsIn 14594 (64+128) = [14615, 14628] ++ greedyGoodSumsRLRRRLRR
  rw [squareSumsIn_append, squareSumsFrom14594]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRLRRVerified

def greedyGoodSumsRLRRRL : List ℕ := greedyGoodSumsRLRRRLL ++ greedyGoodSumsRLRRRLR
theorem greedyGoodSumsRLRRRLVerified : squareSumsIn 14466 320 = greedyGoodSumsRLRRRL := by
  change squareSumsIn 14466 (128+192) = greedyGoodSumsRLRRRLL ++ greedyGoodSumsRLRRRLR
  rw [squareSumsIn_append, greedyGoodSumsRLRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRLRVerified

def greedyGoodSumsRLRRRRL : List ℕ := [14823] ++ [14863, 14876, 14911]
theorem greedyGoodSumsRLRRRRLVerified : squareSumsIn 14786 128 = greedyGoodSumsRLRRRRL := by
  change squareSumsIn 14786 (64+64) = [14823] ++ [14863, 14876, 14911]
  rw [squareSumsIn_append, squareSumsFrom14786]
  exact congrArg (_ ++ ·) squareSumsFrom14850

def greedyGoodSumsRLRRRRRR : List ℕ := [14980, 15011, 15012, 15019] ++ [15066, 15080, 15099]
theorem greedyGoodSumsRLRRRRRRVerified : squareSumsIn 14978 128 = greedyGoodSumsRLRRRRRR := by
  change squareSumsIn 14978 (64+64) = [14980, 15011, 15012, 15019] ++ [15066, 15080, 15099]
  rw [squareSumsIn_append, squareSumsFrom14978]
  exact congrArg (_ ++ ·) squareSumsFrom15042

def greedyGoodSumsRLRRRRR : List ℕ := [14973] ++ greedyGoodSumsRLRRRRRR
theorem greedyGoodSumsRLRRRRRVerified : squareSumsIn 14914 192 = greedyGoodSumsRLRRRRR := by
  change squareSumsIn 14914 (64+128) = [14973] ++ greedyGoodSumsRLRRRRRR
  rw [squareSumsIn_append, squareSumsFrom14914]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRRRRVerified

def greedyGoodSumsRLRRRR : List ℕ := greedyGoodSumsRLRRRRL ++ greedyGoodSumsRLRRRRR
theorem greedyGoodSumsRLRRRRVerified : squareSumsIn 14786 320 = greedyGoodSumsRLRRRR := by
  change squareSumsIn 14786 (128+192) = greedyGoodSumsRLRRRRL ++ greedyGoodSumsRLRRRRR
  rw [squareSumsIn_append, greedyGoodSumsRLRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRRRVerified

def greedyGoodSumsRLRRR : List ℕ := greedyGoodSumsRLRRRL ++ greedyGoodSumsRLRRRR
theorem greedyGoodSumsRLRRRVerified : squareSumsIn 14466 640 = greedyGoodSumsRLRRR := by
  change squareSumsIn 14466 (320+320) = greedyGoodSumsRLRRRL ++ greedyGoodSumsRLRRRR
  rw [squareSumsIn_append, greedyGoodSumsRLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRRVerified

def greedyGoodSumsRLRR : List ℕ := greedyGoodSumsRLRRL ++ greedyGoodSumsRLRRR
theorem greedyGoodSumsRLRRVerified : squareSumsIn 13826 1280 = greedyGoodSumsRLRR := by
  change squareSumsIn 13826 (640+640) = greedyGoodSumsRLRRL ++ greedyGoodSumsRLRRR
  rw [squareSumsIn_append, greedyGoodSumsRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRRVerified

def greedyGoodSumsRLR : List ℕ := greedyGoodSumsRLRL ++ greedyGoodSumsRLRR
theorem greedyGoodSumsRLRVerified : squareSumsIn 12546 2560 = greedyGoodSumsRLR := by
  change squareSumsIn 12546 (1280+1280) = greedyGoodSumsRLRL ++ greedyGoodSumsRLRR
  rw [squareSumsIn_append, greedyGoodSumsRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRRVerified

def greedyGoodSumsRL : List ℕ := greedyGoodSumsRLL ++ greedyGoodSumsRLR
theorem greedyGoodSumsRLVerified : squareSumsIn 10050 5056 = greedyGoodSumsRL := by
  change squareSumsIn 10050 (2496+2560) = greedyGoodSumsRLL ++ greedyGoodSumsRLR
  rw [squareSumsIn_append, greedyGoodSumsRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRLRVerified

def greedyGoodSumsRRLLLLL : List ℕ := [15125] ++ []
theorem greedyGoodSumsRRLLLLLVerified : squareSumsIn 15106 128 = greedyGoodSumsRRLLLLL := by
  change squareSumsIn 15106 (64+64) = [15125] ++ []
  rw [squareSumsIn_append, squareSumsFrom15106]
  exact congrArg (_ ++ ·) squareSumsFrom15170

def greedyGoodSumsRRLLLLR : List ℕ := [15255, 15288] ++ []
theorem greedyGoodSumsRRLLLLRVerified : squareSumsIn 15234 128 = greedyGoodSumsRRLLLLR := by
  change squareSumsIn 15234 (64+64) = [15255, 15288] ++ []
  rw [squareSumsIn_append, squareSumsFrom15234]
  exact congrArg (_ ++ ·) squareSumsFrom15298

def greedyGoodSumsRRLLLL : List ℕ := greedyGoodSumsRRLLLLL ++ greedyGoodSumsRRLLLLR
theorem greedyGoodSumsRRLLLLVerified : squareSumsIn 15106 256 = greedyGoodSumsRRLLLL := by
  change squareSumsIn 15106 (128+128) = greedyGoodSumsRRLLLLL ++ greedyGoodSumsRRLLLLR
  rw [squareSumsIn_append, greedyGoodSumsRRLLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLLLRVerified

def greedyGoodSumsRRLLLRL : List ℕ := [15375, 15400, 15405] ++ [15453]
theorem greedyGoodSumsRRLLLRLVerified : squareSumsIn 15362 128 = greedyGoodSumsRRLLLRL := by
  change squareSumsIn 15362 (64+64) = [15375, 15400, 15405] ++ [15453]
  rw [squareSumsIn_append, squareSumsFrom15362]
  exact congrArg (_ ++ ·) squareSumsFrom15426

def greedyGoodSumsRRLLLRRR : List ℕ := [15554] ++ [15633]
theorem greedyGoodSumsRRLLLRRRVerified : squareSumsIn 15554 128 = greedyGoodSumsRRLLLRRR := by
  change squareSumsIn 15554 (64+64) = [15554] ++ [15633]
  rw [squareSumsIn_append, squareSumsFrom15554]
  exact congrArg (_ ++ ·) squareSumsFrom15618

def greedyGoodSumsRRLLLRR : List ℕ := [15492, 15533] ++ greedyGoodSumsRRLLLRRR
theorem greedyGoodSumsRRLLLRRVerified : squareSumsIn 15490 192 = greedyGoodSumsRRLLLRR := by
  change squareSumsIn 15490 (64+128) = [15492, 15533] ++ greedyGoodSumsRRLLLRRR
  rw [squareSumsIn_append, squareSumsFrom15490]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLLRRRVerified

def greedyGoodSumsRRLLLR : List ℕ := greedyGoodSumsRRLLLRL ++ greedyGoodSumsRRLLLRR
theorem greedyGoodSumsRRLLLRVerified : squareSumsIn 15362 320 = greedyGoodSumsRRLLLR := by
  change squareSumsIn 15362 (128+192) = greedyGoodSumsRRLLLRL ++ greedyGoodSumsRRLLLRR
  rw [squareSumsIn_append, greedyGoodSumsRRLLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLLRRVerified

def greedyGoodSumsRRLLL : List ℕ := greedyGoodSumsRRLLLL ++ greedyGoodSumsRRLLLR
theorem greedyGoodSumsRRLLLVerified : squareSumsIn 15106 576 = greedyGoodSumsRRLLL := by
  change squareSumsIn 15106 (256+320) = greedyGoodSumsRRLLLL ++ greedyGoodSumsRRLLLR
  rw [squareSumsIn_append, greedyGoodSumsRRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLLRVerified

def greedyGoodSumsRRLLRLL : List ℕ := [15695] ++ [15763, 15785]
theorem greedyGoodSumsRRLLRLLVerified : squareSumsIn 15682 128 = greedyGoodSumsRRLLRLL := by
  change squareSumsIn 15682 (64+64) = [15695] ++ [15763, 15785]
  rw [squareSumsIn_append, squareSumsFrom15682]
  exact congrArg (_ ++ ·) squareSumsFrom15746

def greedyGoodSumsRRLLRLRR : List ℕ := [15885, 15925] ++ [15943, 15960, 15972, 15990]
theorem greedyGoodSumsRRLLRLRRVerified : squareSumsIn 15874 128 = greedyGoodSumsRRLLRLRR := by
  change squareSumsIn 15874 (64+64) = [15885, 15925] ++ [15943, 15960, 15972, 15990]
  rw [squareSumsIn_append, squareSumsFrom15874]
  exact congrArg (_ ++ ·) squareSumsFrom15938

def greedyGoodSumsRRLLRLR : List ℕ := [15838, 15850, 15860, 15863, 15868, 15873] ++ greedyGoodSumsRRLLRLRR
theorem greedyGoodSumsRRLLRLRVerified : squareSumsIn 15810 192 = greedyGoodSumsRRLLRLR := by
  change squareSumsIn 15810 (64+128) = [15838, 15850, 15860, 15863, 15868, 15873] ++ greedyGoodSumsRRLLRLRR
  rw [squareSumsIn_append, squareSumsFrom15810]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRLRRVerified

def greedyGoodSumsRRLLRL : List ℕ := greedyGoodSumsRRLLRLL ++ greedyGoodSumsRRLLRLR
theorem greedyGoodSumsRRLLRLVerified : squareSumsIn 15682 320 = greedyGoodSumsRRLLRL := by
  change squareSumsIn 15682 (128+192) = greedyGoodSumsRRLLRLL ++ greedyGoodSumsRRLLRLR
  rw [squareSumsIn_append, greedyGoodSumsRRLLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRLRVerified

def greedyGoodSumsRRLLRRL : List ℕ := [16031, 16038, 16043] ++ [16068, 16079]
theorem greedyGoodSumsRRLLRRLVerified : squareSumsIn 16002 128 = greedyGoodSumsRRLLRRL := by
  change squareSumsIn 16002 (64+64) = [16031, 16038, 16043] ++ [16068, 16079]
  rw [squareSumsIn_append, squareSumsFrom16002]
  exact congrArg (_ ++ ·) squareSumsFrom16066

def greedyGoodSumsRRLLRRRR : List ℕ := [16194] ++ []
theorem greedyGoodSumsRRLLRRRRVerified : squareSumsIn 16194 128 = greedyGoodSumsRRLLRRRR := by
  change squareSumsIn 16194 (64+64) = [16194] ++ []
  rw [squareSumsIn_append, squareSumsFrom16194]
  exact congrArg (_ ++ ·) squareSumsFrom16258

def greedyGoodSumsRRLLRRR : List ℕ := [16192] ++ greedyGoodSumsRRLLRRRR
theorem greedyGoodSumsRRLLRRRVerified : squareSumsIn 16130 192 = greedyGoodSumsRRLLRRR := by
  change squareSumsIn 16130 (64+128) = [16192] ++ greedyGoodSumsRRLLRRRR
  rw [squareSumsIn_append, squareSumsFrom16130]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRRRRVerified

def greedyGoodSumsRRLLRR : List ℕ := greedyGoodSumsRRLLRRL ++ greedyGoodSumsRRLLRRR
theorem greedyGoodSumsRRLLRRVerified : squareSumsIn 16002 320 = greedyGoodSumsRRLLRR := by
  change squareSumsIn 16002 (128+192) = greedyGoodSumsRRLLRRL ++ greedyGoodSumsRRLLRRR
  rw [squareSumsIn_append, greedyGoodSumsRRLLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRRRVerified

def greedyGoodSumsRRLLR : List ℕ := greedyGoodSumsRRLLRL ++ greedyGoodSumsRRLLRR
theorem greedyGoodSumsRRLLRVerified : squareSumsIn 15682 640 = greedyGoodSumsRRLLR := by
  change squareSumsIn 15682 (320+320) = greedyGoodSumsRRLLRL ++ greedyGoodSumsRRLLRR
  rw [squareSumsIn_append, greedyGoodSumsRRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRRVerified

def greedyGoodSumsRRLL : List ℕ := greedyGoodSumsRRLLL ++ greedyGoodSumsRRLLR
theorem greedyGoodSumsRRLLVerified : squareSumsIn 15106 1216 = greedyGoodSumsRRLL := by
  change squareSumsIn 15106 (576+640) = greedyGoodSumsRRLLL ++ greedyGoodSumsRRLLR
  rw [squareSumsIn_append, greedyGoodSumsRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLLRVerified

def greedyGoodSumsRRLRLLL : List ℕ := [16356] ++ [16425]
theorem greedyGoodSumsRRLRLLLVerified : squareSumsIn 16322 128 = greedyGoodSumsRRLRLLL := by
  change squareSumsIn 16322 (64+64) = [16356] ++ [16425]
  rw [squareSumsIn_append, squareSumsFrom16322]
  exact congrArg (_ ++ ·) squareSumsFrom16386

def greedyGoodSumsRRLRLLRR : List ℕ := [16564] ++ [16591, 16605, 16610, 16616]
theorem greedyGoodSumsRRLRLLRRVerified : squareSumsIn 16514 128 = greedyGoodSumsRRLRLLRR := by
  change squareSumsIn 16514 (64+64) = [16564] ++ [16591, 16605, 16610, 16616]
  rw [squareSumsIn_append, squareSumsFrom16514]
  exact congrArg (_ ++ ·) squareSumsFrom16578

def greedyGoodSumsRRLRLLR : List ℕ := [16490] ++ greedyGoodSumsRRLRLLRR
theorem greedyGoodSumsRRLRLLRVerified : squareSumsIn 16450 192 = greedyGoodSumsRRLRLLR := by
  change squareSumsIn 16450 (64+128) = [16490] ++ greedyGoodSumsRRLRLLRR
  rw [squareSumsIn_append, squareSumsFrom16450]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRLLRRVerified

def greedyGoodSumsRRLRLL : List ℕ := greedyGoodSumsRRLRLLL ++ greedyGoodSumsRRLRLLR
theorem greedyGoodSumsRRLRLLVerified : squareSumsIn 16322 320 = greedyGoodSumsRRLRLL := by
  change squareSumsIn 16322 (128+192) = greedyGoodSumsRRLRLLL ++ greedyGoodSumsRRLRLLR
  rw [squareSumsIn_append, greedyGoodSumsRRLRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRLLRVerified

def greedyGoodSumsRRLRLRL : List ℕ := [16679] ++ [16709, 16739]
theorem greedyGoodSumsRRLRLRLVerified : squareSumsIn 16642 128 = greedyGoodSumsRRLRLRL := by
  change squareSumsIn 16642 (64+64) = [16679] ++ [16709, 16739]
  rw [squareSumsIn_append, squareSumsFrom16642]
  exact congrArg (_ ++ ·) squareSumsFrom16706

def greedyGoodSumsRRLRLRRR : List ℕ := [16896] ++ [16928, 16940]
theorem greedyGoodSumsRRLRLRRRVerified : squareSumsIn 16834 128 = greedyGoodSumsRRLRLRRR := by
  change squareSumsIn 16834 (64+64) = [16896] ++ [16928, 16940]
  rw [squareSumsIn_append, squareSumsFrom16834]
  exact congrArg (_ ++ ·) squareSumsFrom16898

def greedyGoodSumsRRLRLRR : List ℕ := [16791, 16795, 16820] ++ greedyGoodSumsRRLRLRRR
theorem greedyGoodSumsRRLRLRRVerified : squareSumsIn 16770 192 = greedyGoodSumsRRLRLRR := by
  change squareSumsIn 16770 (64+128) = [16791, 16795, 16820] ++ greedyGoodSumsRRLRLRRR
  rw [squareSumsIn_append, squareSumsFrom16770]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRLRRRVerified

def greedyGoodSumsRRLRLR : List ℕ := greedyGoodSumsRRLRLRL ++ greedyGoodSumsRRLRLRR
theorem greedyGoodSumsRRLRLRVerified : squareSumsIn 16642 320 = greedyGoodSumsRRLRLR := by
  change squareSumsIn 16642 (128+192) = greedyGoodSumsRRLRLRL ++ greedyGoodSumsRRLRLRR
  rw [squareSumsIn_append, greedyGoodSumsRRLRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRLRRVerified

def greedyGoodSumsRRLRL : List ℕ := greedyGoodSumsRRLRLL ++ greedyGoodSumsRRLRLR
theorem greedyGoodSumsRRLRLVerified : squareSumsIn 16322 640 = greedyGoodSumsRRLRL := by
  change squareSumsIn 16322 (320+320) = greedyGoodSumsRRLRLL ++ greedyGoodSumsRRLRLR
  rw [squareSumsIn_append, greedyGoodSumsRRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRLRVerified

def greedyGoodSumsRRLRRLL : List ℕ := [16992, 16994, 17018] ++ [17040, 17050]
theorem greedyGoodSumsRRLRRLLVerified : squareSumsIn 16962 128 = greedyGoodSumsRRLRRLL := by
  change squareSumsIn 16962 (64+64) = [16992, 16994, 17018] ++ [17040, 17050]
  rw [squareSumsIn_append, squareSumsFrom16962]
  exact congrArg (_ ++ ·) squareSumsFrom17026

def greedyGoodSumsRRLRRLRR : List ℕ := [17186] ++ [17219, 17244, 17268]
theorem greedyGoodSumsRRLRRLRRVerified : squareSumsIn 17154 128 = greedyGoodSumsRRLRRLRR := by
  change squareSumsIn 17154 (64+64) = [17186] ++ [17219, 17244, 17268]
  rw [squareSumsIn_append, squareSumsFrom17154]
  exact congrArg (_ ++ ·) squareSumsFrom17218

def greedyGoodSumsRRLRRLR : List ℕ := [] ++ greedyGoodSumsRRLRRLRR
theorem greedyGoodSumsRRLRRLRVerified : squareSumsIn 17090 192 = greedyGoodSumsRRLRRLR := by
  change squareSumsIn 17090 (64+128) = [] ++ greedyGoodSumsRRLRRLRR
  rw [squareSumsIn_append, squareSumsFrom17090]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRLRRVerified

def greedyGoodSumsRRLRRL : List ℕ := greedyGoodSumsRRLRRLL ++ greedyGoodSumsRRLRRLR
theorem greedyGoodSumsRRLRRLVerified : squareSumsIn 16962 320 = greedyGoodSumsRRLRRL := by
  change squareSumsIn 16962 (128+192) = greedyGoodSumsRRLRRLL ++ greedyGoodSumsRRLRRLR
  rw [squareSumsIn_append, greedyGoodSumsRRLRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRLRVerified

def greedyGoodSumsRRLRRRL : List ℕ := [17294, 17298] ++ [17375, 17392, 17397, 17405]
theorem greedyGoodSumsRRLRRRLVerified : squareSumsIn 17282 128 = greedyGoodSumsRRLRRRL := by
  change squareSumsIn 17282 (64+64) = [17294, 17298] ++ [17375, 17392, 17397, 17405]
  rw [squareSumsIn_append, squareSumsFrom17282]
  exact congrArg (_ ++ ·) squareSumsFrom17346

def greedyGoodSumsRRLRRRRR : List ℕ := [17480, 17503] ++ [17538, 17594]
theorem greedyGoodSumsRRLRRRRRVerified : squareSumsIn 17474 128 = greedyGoodSumsRRLRRRRR := by
  change squareSumsIn 17474 (64+64) = [17480, 17503] ++ [17538, 17594]
  rw [squareSumsIn_append, squareSumsFrom17474]
  exact congrArg (_ ++ ·) squareSumsFrom17538

def greedyGoodSumsRRLRRRR : List ℕ := [17424, 17430, 17458, 17472] ++ greedyGoodSumsRRLRRRRR
theorem greedyGoodSumsRRLRRRRVerified : squareSumsIn 17410 192 = greedyGoodSumsRRLRRRR := by
  change squareSumsIn 17410 (64+128) = [17424, 17430, 17458, 17472] ++ greedyGoodSumsRRLRRRRR
  rw [squareSumsIn_append, squareSumsFrom17410]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRRRRVerified

def greedyGoodSumsRRLRRR : List ℕ := greedyGoodSumsRRLRRRL ++ greedyGoodSumsRRLRRRR
theorem greedyGoodSumsRRLRRRVerified : squareSumsIn 17282 320 = greedyGoodSumsRRLRRR := by
  change squareSumsIn 17282 (128+192) = greedyGoodSumsRRLRRRL ++ greedyGoodSumsRRLRRRR
  rw [squareSumsIn_append, greedyGoodSumsRRLRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRRRVerified

def greedyGoodSumsRRLRR : List ℕ := greedyGoodSumsRRLRRL ++ greedyGoodSumsRRLRRR
theorem greedyGoodSumsRRLRRVerified : squareSumsIn 16962 640 = greedyGoodSumsRRLRR := by
  change squareSumsIn 16962 (320+320) = greedyGoodSumsRRLRRL ++ greedyGoodSumsRRLRRR
  rw [squareSumsIn_append, greedyGoodSumsRRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRRVerified

def greedyGoodSumsRRLR : List ℕ := greedyGoodSumsRRLRL ++ greedyGoodSumsRRLRR
theorem greedyGoodSumsRRLRVerified : squareSumsIn 16322 1280 = greedyGoodSumsRRLR := by
  change squareSumsIn 16322 (640+640) = greedyGoodSumsRRLRL ++ greedyGoodSumsRRLRR
  rw [squareSumsIn_append, greedyGoodSumsRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRRVerified

def greedyGoodSumsRRL : List ℕ := greedyGoodSumsRRLL ++ greedyGoodSumsRRLR
theorem greedyGoodSumsRRLVerified : squareSumsIn 15106 2496 = greedyGoodSumsRRL := by
  change squareSumsIn 15106 (1216+1280) = greedyGoodSumsRRLL ++ greedyGoodSumsRRLR
  rw [squareSumsIn_append, greedyGoodSumsRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRLRVerified

def greedyGoodSumsRRRLLLL : List ℕ := [17615, 17656] ++ [17672]
theorem greedyGoodSumsRRRLLLLVerified : squareSumsIn 17602 128 = greedyGoodSumsRRRLLLL := by
  change squareSumsIn 17602 (64+64) = [17615, 17656] ++ [17672]
  rw [squareSumsIn_append, squareSumsFrom17602]
  exact congrArg (_ ++ ·) squareSumsFrom17666

def greedyGoodSumsRRRLLLRR : List ℕ := [17794, 17856] ++ [17864]
theorem greedyGoodSumsRRRLLLRRVerified : squareSumsIn 17794 128 = greedyGoodSumsRRRLLLRR := by
  change squareSumsIn 17794 (64+64) = [17794, 17856] ++ [17864]
  rw [squareSumsIn_append, squareSumsFrom17794]
  exact congrArg (_ ++ ·) squareSumsFrom17858

def greedyGoodSumsRRRLLLR : List ℕ := [17763] ++ greedyGoodSumsRRRLLLRR
theorem greedyGoodSumsRRRLLLRVerified : squareSumsIn 17730 192 = greedyGoodSumsRRRLLLR := by
  change squareSumsIn 17730 (64+128) = [17763] ++ greedyGoodSumsRRRLLLRR
  rw [squareSumsIn_append, squareSumsFrom17730]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLLLRRVerified

def greedyGoodSumsRRRLLL : List ℕ := greedyGoodSumsRRRLLLL ++ greedyGoodSumsRRRLLLR
theorem greedyGoodSumsRRRLLLVerified : squareSumsIn 17602 320 = greedyGoodSumsRRRLLL := by
  change squareSumsIn 17602 (128+192) = greedyGoodSumsRRRLLLL ++ greedyGoodSumsRRRLLLR
  rw [squareSumsIn_append, greedyGoodSumsRRRLLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLLLRVerified

def greedyGoodSumsRRRLLRL : List ℕ := [17967] ++ [18011, 18018]
theorem greedyGoodSumsRRRLLRLVerified : squareSumsIn 17922 128 = greedyGoodSumsRRRLLRL := by
  change squareSumsIn 17922 (64+64) = [17967] ++ [18011, 18018]
  rw [squareSumsIn_append, squareSumsFrom17922]
  exact congrArg (_ ++ ·) squareSumsFrom17986

def greedyGoodSumsRRRLLRRR : List ℕ := [18146, 18147, 18163, 18171] ++ []
theorem greedyGoodSumsRRRLLRRRVerified : squareSumsIn 18114 128 = greedyGoodSumsRRRLLRRR := by
  change squareSumsIn 18114 (64+64) = [18146, 18147, 18163, 18171] ++ []
  rw [squareSumsIn_append, squareSumsFrom18114]
  exact congrArg (_ ++ ·) squareSumsFrom18178

def greedyGoodSumsRRRLLRR : List ℕ := [18054, 18056, 18072] ++ greedyGoodSumsRRRLLRRR
theorem greedyGoodSumsRRRLLRRVerified : squareSumsIn 18050 192 = greedyGoodSumsRRRLLRR := by
  change squareSumsIn 18050 (64+128) = [18054, 18056, 18072] ++ greedyGoodSumsRRRLLRRR
  rw [squareSumsIn_append, squareSumsFrom18050]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLLRRRVerified

def greedyGoodSumsRRRLLR : List ℕ := greedyGoodSumsRRRLLRL ++ greedyGoodSumsRRRLLRR
theorem greedyGoodSumsRRRLLRVerified : squareSumsIn 17922 320 = greedyGoodSumsRRRLLR := by
  change squareSumsIn 17922 (128+192) = greedyGoodSumsRRRLLRL ++ greedyGoodSumsRRRLLRR
  rw [squareSumsIn_append, greedyGoodSumsRRRLLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLLRRVerified

def greedyGoodSumsRRRLL : List ℕ := greedyGoodSumsRRRLLL ++ greedyGoodSumsRRRLLR
theorem greedyGoodSumsRRRLLVerified : squareSumsIn 17602 640 = greedyGoodSumsRRRLL := by
  change squareSumsIn 17602 (320+320) = greedyGoodSumsRRRLLL ++ greedyGoodSumsRRRLLR
  rw [squareSumsIn_append, greedyGoodSumsRRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLLRVerified

def greedyGoodSumsRRRLRLL : List ℕ := [18249, 18255] ++ [18312, 18323, 18336, 18342]
theorem greedyGoodSumsRRRLRLLVerified : squareSumsIn 18242 128 = greedyGoodSumsRRRLRLL := by
  change squareSumsIn 18242 (64+64) = [18249, 18255] ++ [18312, 18323, 18336, 18342]
  rw [squareSumsIn_append, squareSumsFrom18242]
  exact congrArg (_ ++ ·) squareSumsFrom18306

def greedyGoodSumsRRRLRLRR : List ℕ := [18473] ++ [18560]
theorem greedyGoodSumsRRRLRLRRVerified : squareSumsIn 18434 128 = greedyGoodSumsRRRLRLRR := by
  change squareSumsIn 18434 (64+64) = [18473] ++ [18560]
  rw [squareSumsIn_append, squareSumsFrom18434]
  exact congrArg (_ ++ ·) squareSumsFrom18498

def greedyGoodSumsRRRLRLR : List ℕ := [18391] ++ greedyGoodSumsRRRLRLRR
theorem greedyGoodSumsRRRLRLRVerified : squareSumsIn 18370 192 = greedyGoodSumsRRRLRLR := by
  change squareSumsIn 18370 (64+128) = [18391] ++ greedyGoodSumsRRRLRLRR
  rw [squareSumsIn_append, squareSumsFrom18370]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRLRRVerified

def greedyGoodSumsRRRLRL : List ℕ := greedyGoodSumsRRRLRLL ++ greedyGoodSumsRRRLRLR
theorem greedyGoodSumsRRRLRLVerified : squareSumsIn 18242 320 = greedyGoodSumsRRRLRL := by
  change squareSumsIn 18242 (128+192) = greedyGoodSumsRRRLRLL ++ greedyGoodSumsRRRLRLR
  rw [squareSumsIn_append, greedyGoodSumsRRRLRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRLRVerified

def greedyGoodSumsRRRLRRL : List ℕ := [] ++ [18648]
theorem greedyGoodSumsRRRLRRLVerified : squareSumsIn 18562 128 = greedyGoodSumsRRRLRRL := by
  change squareSumsIn 18562 (64+64) = [] ++ [18648]
  rw [squareSumsIn_append, squareSumsFrom18562]
  exact congrArg (_ ++ ·) squareSumsFrom18626

def greedyGoodSumsRRRLRRRR : List ℕ := [18760, 18763, 18788] ++ [18824, 18834, 18850, 18868, 18870]
theorem greedyGoodSumsRRRLRRRRVerified : squareSumsIn 18754 128 = greedyGoodSumsRRRLRRRR := by
  change squareSumsIn 18754 (64+64) = [18760, 18763, 18788] ++ [18824, 18834, 18850, 18868, 18870]
  rw [squareSumsIn_append, squareSumsFrom18754]
  exact congrArg (_ ++ ·) squareSumsFrom18818

def greedyGoodSumsRRRLRRR : List ℕ := [] ++ greedyGoodSumsRRRLRRRR
theorem greedyGoodSumsRRRLRRRVerified : squareSumsIn 18690 192 = greedyGoodSumsRRRLRRR := by
  change squareSumsIn 18690 (64+128) = [] ++ greedyGoodSumsRRRLRRRR
  rw [squareSumsIn_append, squareSumsFrom18690]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRRRRVerified

def greedyGoodSumsRRRLRR : List ℕ := greedyGoodSumsRRRLRRL ++ greedyGoodSumsRRRLRRR
theorem greedyGoodSumsRRRLRRVerified : squareSumsIn 18562 320 = greedyGoodSumsRRRLRR := by
  change squareSumsIn 18562 (128+192) = greedyGoodSumsRRRLRRL ++ greedyGoodSumsRRRLRRR
  rw [squareSumsIn_append, greedyGoodSumsRRRLRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRRRVerified

def greedyGoodSumsRRRLR : List ℕ := greedyGoodSumsRRRLRL ++ greedyGoodSumsRRRLRR
theorem greedyGoodSumsRRRLRVerified : squareSumsIn 18242 640 = greedyGoodSumsRRRLR := by
  change squareSumsIn 18242 (320+320) = greedyGoodSumsRRRLRL ++ greedyGoodSumsRRRLRR
  rw [squareSumsIn_append, greedyGoodSumsRRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRRVerified

def greedyGoodSumsRRRL : List ℕ := greedyGoodSumsRRRLL ++ greedyGoodSumsRRRLR
theorem greedyGoodSumsRRRLVerified : squareSumsIn 17602 1280 = greedyGoodSumsRRRL := by
  change squareSumsIn 17602 (640+640) = greedyGoodSumsRRRLL ++ greedyGoodSumsRRRLR
  rw [squareSumsIn_append, greedyGoodSumsRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRLRVerified

def greedyGoodSumsRRRRLLL : List ℕ := [18938, 18939, 18942] ++ [19005, 19008]
theorem greedyGoodSumsRRRRLLLVerified : squareSumsIn 18882 128 = greedyGoodSumsRRRRLLL := by
  change squareSumsIn 18882 (64+64) = [18938, 18939, 18942] ++ [19005, 19008]
  rw [squareSumsIn_append, squareSumsFrom18882]
  exact congrArg (_ ++ ·) squareSumsFrom18946

def greedyGoodSumsRRRRLLRR : List ℕ := [19075, 19116, 19125] ++ [19170, 19191, 19192]
theorem greedyGoodSumsRRRRLLRRVerified : squareSumsIn 19074 128 = greedyGoodSumsRRRRLLRR := by
  change squareSumsIn 19074 (64+64) = [19075, 19116, 19125] ++ [19170, 19191, 19192]
  rw [squareSumsIn_append, squareSumsFrom19074]
  exact congrArg (_ ++ ·) squareSumsFrom19138

def greedyGoodSumsRRRRLLR : List ℕ := [19017, 19036] ++ greedyGoodSumsRRRRLLRR
theorem greedyGoodSumsRRRRLLRVerified : squareSumsIn 19010 192 = greedyGoodSumsRRRRLLR := by
  change squareSumsIn 19010 (64+128) = [19017, 19036] ++ greedyGoodSumsRRRRLLRR
  rw [squareSumsIn_append, squareSumsFrom19010]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRLLRRVerified

def greedyGoodSumsRRRRLL : List ℕ := greedyGoodSumsRRRRLLL ++ greedyGoodSumsRRRRLLR
theorem greedyGoodSumsRRRRLLVerified : squareSumsIn 18882 320 = greedyGoodSumsRRRRLL := by
  change squareSumsIn 18882 (128+192) = greedyGoodSumsRRRRLLL ++ greedyGoodSumsRRRRLLR
  rw [squareSumsIn_append, greedyGoodSumsRRRRLLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRLLRVerified

def greedyGoodSumsRRRRLRL : List ℕ := [19208, 19250] ++ [19283]
theorem greedyGoodSumsRRRRLRLVerified : squareSumsIn 19202 128 = greedyGoodSumsRRRRLRL := by
  change squareSumsIn 19202 (64+64) = [19208, 19250] ++ [19283]
  rw [squareSumsIn_append, squareSumsFrom19202]
  exact congrArg (_ ++ ·) squareSumsFrom19266

def greedyGoodSumsRRRRLRRR : List ℕ := [19437] ++ [19485, 19514]
theorem greedyGoodSumsRRRRLRRRVerified : squareSumsIn 19394 128 = greedyGoodSumsRRRRLRRR := by
  change squareSumsIn 19394 (64+64) = [19437] ++ [19485, 19514]
  rw [squareSumsIn_append, squareSumsFrom19394]
  exact congrArg (_ ++ ·) squareSumsFrom19458

def greedyGoodSumsRRRRLRR : List ℕ := [19344, 19370, 19375] ++ greedyGoodSumsRRRRLRRR
theorem greedyGoodSumsRRRRLRRVerified : squareSumsIn 19330 192 = greedyGoodSumsRRRRLRR := by
  change squareSumsIn 19330 (64+128) = [19344, 19370, 19375] ++ greedyGoodSumsRRRRLRRR
  rw [squareSumsIn_append, squareSumsFrom19330]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRLRRRVerified

def greedyGoodSumsRRRRLR : List ℕ := greedyGoodSumsRRRRLRL ++ greedyGoodSumsRRRRLRR
theorem greedyGoodSumsRRRRLRVerified : squareSumsIn 19202 320 = greedyGoodSumsRRRRLR := by
  change squareSumsIn 19202 (128+192) = greedyGoodSumsRRRRLRL ++ greedyGoodSumsRRRRLRR
  rw [squareSumsIn_append, greedyGoodSumsRRRRLRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRLRRVerified

def greedyGoodSumsRRRRL : List ℕ := greedyGoodSumsRRRRLL ++ greedyGoodSumsRRRRLR
theorem greedyGoodSumsRRRRLVerified : squareSumsIn 18882 640 = greedyGoodSumsRRRRL := by
  change squareSumsIn 18882 (320+320) = greedyGoodSumsRRRRLL ++ greedyGoodSumsRRRRLR
  rw [squareSumsIn_append, greedyGoodSumsRRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRLRVerified

def greedyGoodSumsRRRRRLL : List ℕ := [19568] ++ [19588, 19602]
theorem greedyGoodSumsRRRRRLLVerified : squareSumsIn 19522 128 = greedyGoodSumsRRRRRLL := by
  change squareSumsIn 19522 (64+64) = [19568] ++ [19588, 19602]
  rw [squareSumsIn_append, squareSumsFrom19522]
  exact congrArg (_ ++ ·) squareSumsFrom19586

def greedyGoodSumsRRRRRLRR : List ℕ := [19740, 19773] ++ [19782]
theorem greedyGoodSumsRRRRRLRRVerified : squareSumsIn 19714 128 = greedyGoodSumsRRRRRLRR := by
  change squareSumsIn 19714 (64+64) = [19740, 19773] ++ [19782]
  rw [squareSumsIn_append, squareSumsFrom19714]
  exact congrArg (_ ++ ·) squareSumsFrom19778

def greedyGoodSumsRRRRRLR : List ℕ := [19656] ++ greedyGoodSumsRRRRRLRR
theorem greedyGoodSumsRRRRRLRVerified : squareSumsIn 19650 192 = greedyGoodSumsRRRRRLR := by
  change squareSumsIn 19650 (64+128) = [19656] ++ greedyGoodSumsRRRRRLRR
  rw [squareSumsIn_append, squareSumsFrom19650]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRLRRVerified

def greedyGoodSumsRRRRRL : List ℕ := greedyGoodSumsRRRRRLL ++ greedyGoodSumsRRRRRLR
theorem greedyGoodSumsRRRRRLVerified : squareSumsIn 19522 320 = greedyGoodSumsRRRRRL := by
  change squareSumsIn 19522 (128+192) = greedyGoodSumsRRRRRLL ++ greedyGoodSumsRRRRRLR
  rw [squareSumsIn_append, greedyGoodSumsRRRRRLLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRLRVerified

def greedyGoodSumsRRRRRRL : List ℕ := [19899] ++ [19950]
theorem greedyGoodSumsRRRRRRLVerified : squareSumsIn 19842 128 = greedyGoodSumsRRRRRRL := by
  change squareSumsIn 19842 (64+64) = [19899] ++ [19950]
  rw [squareSumsIn_append, squareSumsFrom19842]
  exact congrArg (_ ++ ·) squareSumsFrom19906

def greedyGoodSumsRRRRRRRR : List ℕ := [20088] ++ []
theorem greedyGoodSumsRRRRRRRRVerified : squareSumsIn 20034 93 = greedyGoodSumsRRRRRRRR := by
  change squareSumsIn 20034 (64+29) = [20088] ++ []
  rw [squareSumsIn_append, squareSumsFrom20034]
  exact congrArg (_ ++ ·) squareSumsFrom20098

def greedyGoodSumsRRRRRRR : List ℕ := [19994, 20003, 20016] ++ greedyGoodSumsRRRRRRRR
theorem greedyGoodSumsRRRRRRRVerified : squareSumsIn 19970 157 = greedyGoodSumsRRRRRRR := by
  change squareSumsIn 19970 (64+93) = [19994, 20003, 20016] ++ greedyGoodSumsRRRRRRRR
  rw [squareSumsIn_append, squareSumsFrom19970]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRRRRVerified

def greedyGoodSumsRRRRRR : List ℕ := greedyGoodSumsRRRRRRL ++ greedyGoodSumsRRRRRRR
theorem greedyGoodSumsRRRRRRVerified : squareSumsIn 19842 285 = greedyGoodSumsRRRRRR := by
  change squareSumsIn 19842 (128+157) = greedyGoodSumsRRRRRRL ++ greedyGoodSumsRRRRRRR
  rw [squareSumsIn_append, greedyGoodSumsRRRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRRRVerified

def greedyGoodSumsRRRRR : List ℕ := greedyGoodSumsRRRRRL ++ greedyGoodSumsRRRRRR
theorem greedyGoodSumsRRRRRVerified : squareSumsIn 19522 605 = greedyGoodSumsRRRRR := by
  change squareSumsIn 19522 (320+285) = greedyGoodSumsRRRRRL ++ greedyGoodSumsRRRRRR
  rw [squareSumsIn_append, greedyGoodSumsRRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRRVerified

def greedyGoodSumsRRRR : List ℕ := greedyGoodSumsRRRRL ++ greedyGoodSumsRRRRR
theorem greedyGoodSumsRRRRVerified : squareSumsIn 18882 1245 = greedyGoodSumsRRRR := by
  change squareSumsIn 18882 (640+605) = greedyGoodSumsRRRRL ++ greedyGoodSumsRRRRR
  rw [squareSumsIn_append, greedyGoodSumsRRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRRVerified

def greedyGoodSumsRRR : List ℕ := greedyGoodSumsRRRL ++ greedyGoodSumsRRRR
theorem greedyGoodSumsRRRVerified : squareSumsIn 17602 2525 = greedyGoodSumsRRR := by
  change squareSumsIn 17602 (1280+1245) = greedyGoodSumsRRRL ++ greedyGoodSumsRRRR
  rw [squareSumsIn_append, greedyGoodSumsRRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRRVerified

def greedyGoodSumsRR : List ℕ := greedyGoodSumsRRL ++ greedyGoodSumsRRR
theorem greedyGoodSumsRRVerified : squareSumsIn 15106 5021 = greedyGoodSumsRR := by
  change squareSumsIn 15106 (2496+2525) = greedyGoodSumsRRL ++ greedyGoodSumsRRR
  rw [squareSumsIn_append, greedyGoodSumsRRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRRVerified

def greedyGoodSumsR : List ℕ := greedyGoodSumsRL ++ greedyGoodSumsRR
theorem greedyGoodSumsRVerified : squareSumsIn 10050 10077 = greedyGoodSumsR := by
  change squareSumsIn 10050 (5056+5021) = greedyGoodSumsRL ++ greedyGoodSumsRR
  rw [squareSumsIn_append, greedyGoodSumsRLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRRVerified

def greedyGoodSums : List ℕ := greedyGoodSumsL ++ greedyGoodSumsR
theorem greedyGoodSumsVerified : squareSumsIn 2 20125 = greedyGoodSums := by
  change squareSumsIn 2 (10048+10077) = greedyGoodSumsL ++ greedyGoodSumsR
  rw [squareSumsIn_append, greedyGoodSumsLVerified]
  exact congrArg (_ ++ ·) greedyGoodSumsRVerified
