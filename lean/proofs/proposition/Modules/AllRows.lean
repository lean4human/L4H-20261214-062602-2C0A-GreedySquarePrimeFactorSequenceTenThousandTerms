import RowCertificates00
import RowCertificates01
import RowCertificates02
import RowCertificates03
import RowCertificates04
import RowCertificates05
import RowCertificates06
import RowCertificates07
import RowCertificates08
import RowCertificates09
import RowCertificates10
import RowCertificates11
import RowCertificates12
import RowCertificates13
import RowCertificates14
import RowCertificates15
import RowCertificates16
import RowCertificates17
import RowCertificates18
import RowCertificates19

theorem allPackedRowsLLLLLLLL : packedRowBatch 0 64 = true :=
  packedRowBatch_of_append 0 32 32 greedyRowsFrom0 greedyRowsFrom32

theorem allPackedRowsLLLLLLL : packedRowBatch 0 96 = true :=
  packedRowBatch_of_append 0 64 32 allPackedRowsLLLLLLLL greedyRowsFrom64

theorem allPackedRowsLLLLLLR : packedRowBatch 96 64 = true :=
  packedRowBatch_of_append 96 32 32 greedyRowsFrom96 greedyRowsFrom128

theorem allPackedRowsLLLLLL : packedRowBatch 0 160 = true :=
  packedRowBatch_of_append 0 96 64 allPackedRowsLLLLLLL allPackedRowsLLLLLLR

theorem allPackedRowsLLLLLRLL : packedRowBatch 160 64 = true :=
  packedRowBatch_of_append 160 32 32 greedyRowsFrom160 greedyRowsFrom192

theorem allPackedRowsLLLLLRL : packedRowBatch 160 96 = true :=
  packedRowBatch_of_append 160 64 32 allPackedRowsLLLLLRLL greedyRowsFrom224

theorem allPackedRowsLLLLLRR : packedRowBatch 256 64 = true :=
  packedRowBatch_of_append 256 32 32 greedyRowsFrom256 greedyRowsFrom288

theorem allPackedRowsLLLLLR : packedRowBatch 160 160 = true :=
  packedRowBatch_of_append 160 96 64 allPackedRowsLLLLLRL allPackedRowsLLLLLRR

theorem allPackedRowsLLLLL : packedRowBatch 0 320 = true :=
  packedRowBatch_of_append 0 160 160 allPackedRowsLLLLLL allPackedRowsLLLLLR

theorem allPackedRowsLLLLRLLL : packedRowBatch 320 64 = true :=
  packedRowBatch_of_append 320 32 32 greedyRowsFrom320 greedyRowsFrom352

theorem allPackedRowsLLLLRLL : packedRowBatch 320 96 = true :=
  packedRowBatch_of_append 320 64 32 allPackedRowsLLLLRLLL greedyRowsFrom384

theorem allPackedRowsLLLLRLR : packedRowBatch 416 64 = true :=
  packedRowBatch_of_append 416 32 32 greedyRowsFrom416 greedyRowsFrom448

theorem allPackedRowsLLLLRL : packedRowBatch 320 160 = true :=
  packedRowBatch_of_append 320 96 64 allPackedRowsLLLLRLL allPackedRowsLLLLRLR

theorem allPackedRowsLLLLRRLL : packedRowBatch 480 64 = true :=
  packedRowBatch_of_append 480 32 32 greedyRowsFrom480 greedyRowsFrom512

theorem allPackedRowsLLLLRRL : packedRowBatch 480 96 = true :=
  packedRowBatch_of_append 480 64 32 allPackedRowsLLLLRRLL greedyRowsFrom544

theorem allPackedRowsLLLLRRR : packedRowBatch 576 64 = true :=
  packedRowBatch_of_append 576 32 32 greedyRowsFrom576 greedyRowsFrom608

theorem allPackedRowsLLLLRR : packedRowBatch 480 160 = true :=
  packedRowBatch_of_append 480 96 64 allPackedRowsLLLLRRL allPackedRowsLLLLRRR

theorem allPackedRowsLLLLR : packedRowBatch 320 320 = true :=
  packedRowBatch_of_append 320 160 160 allPackedRowsLLLLRL allPackedRowsLLLLRR

theorem allPackedRowsLLLL : packedRowBatch 0 640 = true :=
  packedRowBatch_of_append 0 320 320 allPackedRowsLLLLL allPackedRowsLLLLR

theorem allPackedRowsLLLRLLLL : packedRowBatch 640 64 = true :=
  packedRowBatch_of_append 640 32 32 greedyRowsFrom640 greedyRowsFrom672

theorem allPackedRowsLLLRLLL : packedRowBatch 640 96 = true :=
  packedRowBatch_of_append 640 64 32 allPackedRowsLLLRLLLL greedyRowsFrom704

theorem allPackedRowsLLLRLLR : packedRowBatch 736 64 = true :=
  packedRowBatch_of_append 736 32 32 greedyRowsFrom736 greedyRowsFrom768

theorem allPackedRowsLLLRLL : packedRowBatch 640 160 = true :=
  packedRowBatch_of_append 640 96 64 allPackedRowsLLLRLLL allPackedRowsLLLRLLR

theorem allPackedRowsLLLRLRLL : packedRowBatch 800 64 = true :=
  packedRowBatch_of_append 800 32 32 greedyRowsFrom800 greedyRowsFrom832

theorem allPackedRowsLLLRLRL : packedRowBatch 800 96 = true :=
  packedRowBatch_of_append 800 64 32 allPackedRowsLLLRLRLL greedyRowsFrom864

theorem allPackedRowsLLLRLRR : packedRowBatch 896 64 = true :=
  packedRowBatch_of_append 896 32 32 greedyRowsFrom896 greedyRowsFrom928

theorem allPackedRowsLLLRLR : packedRowBatch 800 160 = true :=
  packedRowBatch_of_append 800 96 64 allPackedRowsLLLRLRL allPackedRowsLLLRLRR

theorem allPackedRowsLLLRL : packedRowBatch 640 320 = true :=
  packedRowBatch_of_append 640 160 160 allPackedRowsLLLRLL allPackedRowsLLLRLR

theorem allPackedRowsLLLRRLLL : packedRowBatch 960 64 = true :=
  packedRowBatch_of_append 960 32 32 greedyRowsFrom960 greedyRowsFrom992

theorem allPackedRowsLLLRRLL : packedRowBatch 960 96 = true :=
  packedRowBatch_of_append 960 64 32 allPackedRowsLLLRRLLL greedyRowsFrom1024

theorem allPackedRowsLLLRRLR : packedRowBatch 1056 64 = true :=
  packedRowBatch_of_append 1056 32 32 greedyRowsFrom1056 greedyRowsFrom1088

theorem allPackedRowsLLLRRL : packedRowBatch 960 160 = true :=
  packedRowBatch_of_append 960 96 64 allPackedRowsLLLRRLL allPackedRowsLLLRRLR

theorem allPackedRowsLLLRRRLL : packedRowBatch 1120 64 = true :=
  packedRowBatch_of_append 1120 32 32 greedyRowsFrom1120 greedyRowsFrom1152

theorem allPackedRowsLLLRRRL : packedRowBatch 1120 96 = true :=
  packedRowBatch_of_append 1120 64 32 allPackedRowsLLLRRRLL greedyRowsFrom1184

theorem allPackedRowsLLLRRRR : packedRowBatch 1216 64 = true :=
  packedRowBatch_of_append 1216 32 32 greedyRowsFrom1216 greedyRowsFrom1248

theorem allPackedRowsLLLRRR : packedRowBatch 1120 160 = true :=
  packedRowBatch_of_append 1120 96 64 allPackedRowsLLLRRRL allPackedRowsLLLRRRR

theorem allPackedRowsLLLRR : packedRowBatch 960 320 = true :=
  packedRowBatch_of_append 960 160 160 allPackedRowsLLLRRL allPackedRowsLLLRRR

theorem allPackedRowsLLLR : packedRowBatch 640 640 = true :=
  packedRowBatch_of_append 640 320 320 allPackedRowsLLLRL allPackedRowsLLLRR

theorem allPackedRowsLLL : packedRowBatch 0 1280 = true :=
  packedRowBatch_of_append 0 640 640 allPackedRowsLLLL allPackedRowsLLLR

theorem allPackedRowsLLRLLLLL : packedRowBatch 1280 64 = true :=
  packedRowBatch_of_append 1280 32 32 greedyRowsFrom1280 greedyRowsFrom1312

theorem allPackedRowsLLRLLLL : packedRowBatch 1280 96 = true :=
  packedRowBatch_of_append 1280 64 32 allPackedRowsLLRLLLLL greedyRowsFrom1344

theorem allPackedRowsLLRLLLR : packedRowBatch 1376 64 = true :=
  packedRowBatch_of_append 1376 32 32 greedyRowsFrom1376 greedyRowsFrom1408

theorem allPackedRowsLLRLLL : packedRowBatch 1280 160 = true :=
  packedRowBatch_of_append 1280 96 64 allPackedRowsLLRLLLL allPackedRowsLLRLLLR

theorem allPackedRowsLLRLLRLL : packedRowBatch 1440 64 = true :=
  packedRowBatch_of_append 1440 32 32 greedyRowsFrom1440 greedyRowsFrom1472

theorem allPackedRowsLLRLLRL : packedRowBatch 1440 96 = true :=
  packedRowBatch_of_append 1440 64 32 allPackedRowsLLRLLRLL greedyRowsFrom1504

theorem allPackedRowsLLRLLRR : packedRowBatch 1536 64 = true :=
  packedRowBatch_of_append 1536 32 32 greedyRowsFrom1536 greedyRowsFrom1568

theorem allPackedRowsLLRLLR : packedRowBatch 1440 160 = true :=
  packedRowBatch_of_append 1440 96 64 allPackedRowsLLRLLRL allPackedRowsLLRLLRR

theorem allPackedRowsLLRLL : packedRowBatch 1280 320 = true :=
  packedRowBatch_of_append 1280 160 160 allPackedRowsLLRLLL allPackedRowsLLRLLR

theorem allPackedRowsLLRLRLLL : packedRowBatch 1600 64 = true :=
  packedRowBatch_of_append 1600 32 32 greedyRowsFrom1600 greedyRowsFrom1632

theorem allPackedRowsLLRLRLL : packedRowBatch 1600 96 = true :=
  packedRowBatch_of_append 1600 64 32 allPackedRowsLLRLRLLL greedyRowsFrom1664

theorem allPackedRowsLLRLRLR : packedRowBatch 1696 64 = true :=
  packedRowBatch_of_append 1696 32 32 greedyRowsFrom1696 greedyRowsFrom1728

theorem allPackedRowsLLRLRL : packedRowBatch 1600 160 = true :=
  packedRowBatch_of_append 1600 96 64 allPackedRowsLLRLRLL allPackedRowsLLRLRLR

theorem allPackedRowsLLRLRRLL : packedRowBatch 1760 64 = true :=
  packedRowBatch_of_append 1760 32 32 greedyRowsFrom1760 greedyRowsFrom1792

theorem allPackedRowsLLRLRRL : packedRowBatch 1760 96 = true :=
  packedRowBatch_of_append 1760 64 32 allPackedRowsLLRLRRLL greedyRowsFrom1824

theorem allPackedRowsLLRLRRR : packedRowBatch 1856 64 = true :=
  packedRowBatch_of_append 1856 32 32 greedyRowsFrom1856 greedyRowsFrom1888

theorem allPackedRowsLLRLRR : packedRowBatch 1760 160 = true :=
  packedRowBatch_of_append 1760 96 64 allPackedRowsLLRLRRL allPackedRowsLLRLRRR

theorem allPackedRowsLLRLR : packedRowBatch 1600 320 = true :=
  packedRowBatch_of_append 1600 160 160 allPackedRowsLLRLRL allPackedRowsLLRLRR

theorem allPackedRowsLLRL : packedRowBatch 1280 640 = true :=
  packedRowBatch_of_append 1280 320 320 allPackedRowsLLRLL allPackedRowsLLRLR

theorem allPackedRowsLLRRLLLL : packedRowBatch 1920 64 = true :=
  packedRowBatch_of_append 1920 32 32 greedyRowsFrom1920 greedyRowsFrom1952

theorem allPackedRowsLLRRLLL : packedRowBatch 1920 96 = true :=
  packedRowBatch_of_append 1920 64 32 allPackedRowsLLRRLLLL greedyRowsFrom1984

theorem allPackedRowsLLRRLLR : packedRowBatch 2016 64 = true :=
  packedRowBatch_of_append 2016 32 32 greedyRowsFrom2016 greedyRowsFrom2048

theorem allPackedRowsLLRRLL : packedRowBatch 1920 160 = true :=
  packedRowBatch_of_append 1920 96 64 allPackedRowsLLRRLLL allPackedRowsLLRRLLR

theorem allPackedRowsLLRRLRLL : packedRowBatch 2080 64 = true :=
  packedRowBatch_of_append 2080 32 32 greedyRowsFrom2080 greedyRowsFrom2112

theorem allPackedRowsLLRRLRL : packedRowBatch 2080 96 = true :=
  packedRowBatch_of_append 2080 64 32 allPackedRowsLLRRLRLL greedyRowsFrom2144

theorem allPackedRowsLLRRLRR : packedRowBatch 2176 64 = true :=
  packedRowBatch_of_append 2176 32 32 greedyRowsFrom2176 greedyRowsFrom2208

theorem allPackedRowsLLRRLR : packedRowBatch 2080 160 = true :=
  packedRowBatch_of_append 2080 96 64 allPackedRowsLLRRLRL allPackedRowsLLRRLRR

theorem allPackedRowsLLRRL : packedRowBatch 1920 320 = true :=
  packedRowBatch_of_append 1920 160 160 allPackedRowsLLRRLL allPackedRowsLLRRLR

theorem allPackedRowsLLRRRLLL : packedRowBatch 2240 64 = true :=
  packedRowBatch_of_append 2240 32 32 greedyRowsFrom2240 greedyRowsFrom2272

theorem allPackedRowsLLRRRLL : packedRowBatch 2240 96 = true :=
  packedRowBatch_of_append 2240 64 32 allPackedRowsLLRRRLLL greedyRowsFrom2304

theorem allPackedRowsLLRRRLR : packedRowBatch 2336 64 = true :=
  packedRowBatch_of_append 2336 32 32 greedyRowsFrom2336 greedyRowsFrom2368

theorem allPackedRowsLLRRRL : packedRowBatch 2240 160 = true :=
  packedRowBatch_of_append 2240 96 64 allPackedRowsLLRRRLL allPackedRowsLLRRRLR

theorem allPackedRowsLLRRRRL : packedRowBatch 2400 64 = true :=
  packedRowBatch_of_append 2400 32 32 greedyRowsFrom2400 greedyRowsFrom2432

theorem allPackedRowsLLRRRRR : packedRowBatch 2464 64 = true :=
  packedRowBatch_of_append 2464 32 32 greedyRowsFrom2464 greedyRowsFrom2496

theorem allPackedRowsLLRRRR : packedRowBatch 2400 128 = true :=
  packedRowBatch_of_append 2400 64 64 allPackedRowsLLRRRRL allPackedRowsLLRRRRR

theorem allPackedRowsLLRRR : packedRowBatch 2240 288 = true :=
  packedRowBatch_of_append 2240 160 128 allPackedRowsLLRRRL allPackedRowsLLRRRR

theorem allPackedRowsLLRR : packedRowBatch 1920 608 = true :=
  packedRowBatch_of_append 1920 320 288 allPackedRowsLLRRL allPackedRowsLLRRR

theorem allPackedRowsLLR : packedRowBatch 1280 1248 = true :=
  packedRowBatch_of_append 1280 640 608 allPackedRowsLLRL allPackedRowsLLRR

theorem allPackedRowsLL : packedRowBatch 0 2528 = true :=
  packedRowBatch_of_append 0 1280 1248 allPackedRowsLLL allPackedRowsLLR

theorem allPackedRowsLRLLLLLL : packedRowBatch 2528 64 = true :=
  packedRowBatch_of_append 2528 32 32 greedyRowsFrom2528 greedyRowsFrom2560

theorem allPackedRowsLRLLLLL : packedRowBatch 2528 96 = true :=
  packedRowBatch_of_append 2528 64 32 allPackedRowsLRLLLLLL greedyRowsFrom2592

theorem allPackedRowsLRLLLLR : packedRowBatch 2624 64 = true :=
  packedRowBatch_of_append 2624 32 32 greedyRowsFrom2624 greedyRowsFrom2656

theorem allPackedRowsLRLLLL : packedRowBatch 2528 160 = true :=
  packedRowBatch_of_append 2528 96 64 allPackedRowsLRLLLLL allPackedRowsLRLLLLR

theorem allPackedRowsLRLLLRLL : packedRowBatch 2688 64 = true :=
  packedRowBatch_of_append 2688 32 32 greedyRowsFrom2688 greedyRowsFrom2720

theorem allPackedRowsLRLLLRL : packedRowBatch 2688 96 = true :=
  packedRowBatch_of_append 2688 64 32 allPackedRowsLRLLLRLL greedyRowsFrom2752

theorem allPackedRowsLRLLLRR : packedRowBatch 2784 64 = true :=
  packedRowBatch_of_append 2784 32 32 greedyRowsFrom2784 greedyRowsFrom2816

theorem allPackedRowsLRLLLR : packedRowBatch 2688 160 = true :=
  packedRowBatch_of_append 2688 96 64 allPackedRowsLRLLLRL allPackedRowsLRLLLRR

theorem allPackedRowsLRLLL : packedRowBatch 2528 320 = true :=
  packedRowBatch_of_append 2528 160 160 allPackedRowsLRLLLL allPackedRowsLRLLLR

theorem allPackedRowsLRLLRLLL : packedRowBatch 2848 64 = true :=
  packedRowBatch_of_append 2848 32 32 greedyRowsFrom2848 greedyRowsFrom2880

theorem allPackedRowsLRLLRLL : packedRowBatch 2848 96 = true :=
  packedRowBatch_of_append 2848 64 32 allPackedRowsLRLLRLLL greedyRowsFrom2912

theorem allPackedRowsLRLLRLR : packedRowBatch 2944 64 = true :=
  packedRowBatch_of_append 2944 32 32 greedyRowsFrom2944 greedyRowsFrom2976

theorem allPackedRowsLRLLRL : packedRowBatch 2848 160 = true :=
  packedRowBatch_of_append 2848 96 64 allPackedRowsLRLLRLL allPackedRowsLRLLRLR

theorem allPackedRowsLRLLRRLL : packedRowBatch 3008 64 = true :=
  packedRowBatch_of_append 3008 32 32 greedyRowsFrom3008 greedyRowsFrom3040

theorem allPackedRowsLRLLRRL : packedRowBatch 3008 96 = true :=
  packedRowBatch_of_append 3008 64 32 allPackedRowsLRLLRRLL greedyRowsFrom3072

theorem allPackedRowsLRLLRRR : packedRowBatch 3104 64 = true :=
  packedRowBatch_of_append 3104 32 32 greedyRowsFrom3104 greedyRowsFrom3136

theorem allPackedRowsLRLLRR : packedRowBatch 3008 160 = true :=
  packedRowBatch_of_append 3008 96 64 allPackedRowsLRLLRRL allPackedRowsLRLLRRR

theorem allPackedRowsLRLLR : packedRowBatch 2848 320 = true :=
  packedRowBatch_of_append 2848 160 160 allPackedRowsLRLLRL allPackedRowsLRLLRR

theorem allPackedRowsLRLL : packedRowBatch 2528 640 = true :=
  packedRowBatch_of_append 2528 320 320 allPackedRowsLRLLL allPackedRowsLRLLR

theorem allPackedRowsLRLRLLLL : packedRowBatch 3168 64 = true :=
  packedRowBatch_of_append 3168 32 32 greedyRowsFrom3168 greedyRowsFrom3200

theorem allPackedRowsLRLRLLL : packedRowBatch 3168 96 = true :=
  packedRowBatch_of_append 3168 64 32 allPackedRowsLRLRLLLL greedyRowsFrom3232

theorem allPackedRowsLRLRLLR : packedRowBatch 3264 64 = true :=
  packedRowBatch_of_append 3264 32 32 greedyRowsFrom3264 greedyRowsFrom3296

theorem allPackedRowsLRLRLL : packedRowBatch 3168 160 = true :=
  packedRowBatch_of_append 3168 96 64 allPackedRowsLRLRLLL allPackedRowsLRLRLLR

theorem allPackedRowsLRLRLRLL : packedRowBatch 3328 64 = true :=
  packedRowBatch_of_append 3328 32 32 greedyRowsFrom3328 greedyRowsFrom3360

theorem allPackedRowsLRLRLRL : packedRowBatch 3328 96 = true :=
  packedRowBatch_of_append 3328 64 32 allPackedRowsLRLRLRLL greedyRowsFrom3392

theorem allPackedRowsLRLRLRR : packedRowBatch 3424 64 = true :=
  packedRowBatch_of_append 3424 32 32 greedyRowsFrom3424 greedyRowsFrom3456

theorem allPackedRowsLRLRLR : packedRowBatch 3328 160 = true :=
  packedRowBatch_of_append 3328 96 64 allPackedRowsLRLRLRL allPackedRowsLRLRLRR

theorem allPackedRowsLRLRL : packedRowBatch 3168 320 = true :=
  packedRowBatch_of_append 3168 160 160 allPackedRowsLRLRLL allPackedRowsLRLRLR

theorem allPackedRowsLRLRRLLL : packedRowBatch 3488 64 = true :=
  packedRowBatch_of_append 3488 32 32 greedyRowsFrom3488 greedyRowsFrom3520

theorem allPackedRowsLRLRRLL : packedRowBatch 3488 96 = true :=
  packedRowBatch_of_append 3488 64 32 allPackedRowsLRLRRLLL greedyRowsFrom3552

theorem allPackedRowsLRLRRLR : packedRowBatch 3584 64 = true :=
  packedRowBatch_of_append 3584 32 32 greedyRowsFrom3584 greedyRowsFrom3616

theorem allPackedRowsLRLRRL : packedRowBatch 3488 160 = true :=
  packedRowBatch_of_append 3488 96 64 allPackedRowsLRLRRLL allPackedRowsLRLRRLR

theorem allPackedRowsLRLRRRL : packedRowBatch 3648 64 = true :=
  packedRowBatch_of_append 3648 32 32 greedyRowsFrom3648 greedyRowsFrom3680

theorem allPackedRowsLRLRRRR : packedRowBatch 3712 64 = true :=
  packedRowBatch_of_append 3712 32 32 greedyRowsFrom3712 greedyRowsFrom3744

theorem allPackedRowsLRLRRR : packedRowBatch 3648 128 = true :=
  packedRowBatch_of_append 3648 64 64 allPackedRowsLRLRRRL allPackedRowsLRLRRRR

theorem allPackedRowsLRLRR : packedRowBatch 3488 288 = true :=
  packedRowBatch_of_append 3488 160 128 allPackedRowsLRLRRL allPackedRowsLRLRRR

theorem allPackedRowsLRLR : packedRowBatch 3168 608 = true :=
  packedRowBatch_of_append 3168 320 288 allPackedRowsLRLRL allPackedRowsLRLRR

theorem allPackedRowsLRL : packedRowBatch 2528 1248 = true :=
  packedRowBatch_of_append 2528 640 608 allPackedRowsLRLL allPackedRowsLRLR

theorem allPackedRowsLRRLLLLL : packedRowBatch 3776 64 = true :=
  packedRowBatch_of_append 3776 32 32 greedyRowsFrom3776 greedyRowsFrom3808

theorem allPackedRowsLRRLLLL : packedRowBatch 3776 96 = true :=
  packedRowBatch_of_append 3776 64 32 allPackedRowsLRRLLLLL greedyRowsFrom3840

theorem allPackedRowsLRRLLLR : packedRowBatch 3872 64 = true :=
  packedRowBatch_of_append 3872 32 32 greedyRowsFrom3872 greedyRowsFrom3904

theorem allPackedRowsLRRLLL : packedRowBatch 3776 160 = true :=
  packedRowBatch_of_append 3776 96 64 allPackedRowsLRRLLLL allPackedRowsLRRLLLR

theorem allPackedRowsLRRLLRLL : packedRowBatch 3936 64 = true :=
  packedRowBatch_of_append 3936 32 32 greedyRowsFrom3936 greedyRowsFrom3968

theorem allPackedRowsLRRLLRL : packedRowBatch 3936 96 = true :=
  packedRowBatch_of_append 3936 64 32 allPackedRowsLRRLLRLL greedyRowsFrom4000

theorem allPackedRowsLRRLLRR : packedRowBatch 4032 64 = true :=
  packedRowBatch_of_append 4032 32 32 greedyRowsFrom4032 greedyRowsFrom4064

theorem allPackedRowsLRRLLR : packedRowBatch 3936 160 = true :=
  packedRowBatch_of_append 3936 96 64 allPackedRowsLRRLLRL allPackedRowsLRRLLRR

theorem allPackedRowsLRRLL : packedRowBatch 3776 320 = true :=
  packedRowBatch_of_append 3776 160 160 allPackedRowsLRRLLL allPackedRowsLRRLLR

theorem allPackedRowsLRRLRLLL : packedRowBatch 4096 64 = true :=
  packedRowBatch_of_append 4096 32 32 greedyRowsFrom4096 greedyRowsFrom4128

theorem allPackedRowsLRRLRLL : packedRowBatch 4096 96 = true :=
  packedRowBatch_of_append 4096 64 32 allPackedRowsLRRLRLLL greedyRowsFrom4160

theorem allPackedRowsLRRLRLR : packedRowBatch 4192 64 = true :=
  packedRowBatch_of_append 4192 32 32 greedyRowsFrom4192 greedyRowsFrom4224

theorem allPackedRowsLRRLRL : packedRowBatch 4096 160 = true :=
  packedRowBatch_of_append 4096 96 64 allPackedRowsLRRLRLL allPackedRowsLRRLRLR

theorem allPackedRowsLRRLRRLL : packedRowBatch 4256 64 = true :=
  packedRowBatch_of_append 4256 32 32 greedyRowsFrom4256 greedyRowsFrom4288

theorem allPackedRowsLRRLRRL : packedRowBatch 4256 96 = true :=
  packedRowBatch_of_append 4256 64 32 allPackedRowsLRRLRRLL greedyRowsFrom4320

theorem allPackedRowsLRRLRRR : packedRowBatch 4352 64 = true :=
  packedRowBatch_of_append 4352 32 32 greedyRowsFrom4352 greedyRowsFrom4384

theorem allPackedRowsLRRLRR : packedRowBatch 4256 160 = true :=
  packedRowBatch_of_append 4256 96 64 allPackedRowsLRRLRRL allPackedRowsLRRLRRR

theorem allPackedRowsLRRLR : packedRowBatch 4096 320 = true :=
  packedRowBatch_of_append 4096 160 160 allPackedRowsLRRLRL allPackedRowsLRRLRR

theorem allPackedRowsLRRL : packedRowBatch 3776 640 = true :=
  packedRowBatch_of_append 3776 320 320 allPackedRowsLRRLL allPackedRowsLRRLR

theorem allPackedRowsLRRRLLLL : packedRowBatch 4416 64 = true :=
  packedRowBatch_of_append 4416 32 32 greedyRowsFrom4416 greedyRowsFrom4448

theorem allPackedRowsLRRRLLL : packedRowBatch 4416 96 = true :=
  packedRowBatch_of_append 4416 64 32 allPackedRowsLRRRLLLL greedyRowsFrom4480

theorem allPackedRowsLRRRLLR : packedRowBatch 4512 64 = true :=
  packedRowBatch_of_append 4512 32 32 greedyRowsFrom4512 greedyRowsFrom4544

theorem allPackedRowsLRRRLL : packedRowBatch 4416 160 = true :=
  packedRowBatch_of_append 4416 96 64 allPackedRowsLRRRLLL allPackedRowsLRRRLLR

theorem allPackedRowsLRRRLRLL : packedRowBatch 4576 64 = true :=
  packedRowBatch_of_append 4576 32 32 greedyRowsFrom4576 greedyRowsFrom4608

theorem allPackedRowsLRRRLRL : packedRowBatch 4576 96 = true :=
  packedRowBatch_of_append 4576 64 32 allPackedRowsLRRRLRLL greedyRowsFrom4640

theorem allPackedRowsLRRRLRR : packedRowBatch 4672 64 = true :=
  packedRowBatch_of_append 4672 32 32 greedyRowsFrom4672 greedyRowsFrom4704

theorem allPackedRowsLRRRLR : packedRowBatch 4576 160 = true :=
  packedRowBatch_of_append 4576 96 64 allPackedRowsLRRRLRL allPackedRowsLRRRLRR

theorem allPackedRowsLRRRL : packedRowBatch 4416 320 = true :=
  packedRowBatch_of_append 4416 160 160 allPackedRowsLRRRLL allPackedRowsLRRRLR

theorem allPackedRowsLRRRRLLL : packedRowBatch 4736 64 = true :=
  packedRowBatch_of_append 4736 32 32 greedyRowsFrom4736 greedyRowsFrom4768

theorem allPackedRowsLRRRRLL : packedRowBatch 4736 96 = true :=
  packedRowBatch_of_append 4736 64 32 allPackedRowsLRRRRLLL greedyRowsFrom4800

theorem allPackedRowsLRRRRLR : packedRowBatch 4832 64 = true :=
  packedRowBatch_of_append 4832 32 32 greedyRowsFrom4832 greedyRowsFrom4864

theorem allPackedRowsLRRRRL : packedRowBatch 4736 160 = true :=
  packedRowBatch_of_append 4736 96 64 allPackedRowsLRRRRLL allPackedRowsLRRRRLR

theorem allPackedRowsLRRRRRL : packedRowBatch 4896 64 = true :=
  packedRowBatch_of_append 4896 32 32 greedyRowsFrom4896 greedyRowsFrom4928

theorem allPackedRowsLRRRRRR : packedRowBatch 4960 64 = true :=
  packedRowBatch_of_append 4960 32 32 greedyRowsFrom4960 greedyRowsFrom4992

theorem allPackedRowsLRRRRR : packedRowBatch 4896 128 = true :=
  packedRowBatch_of_append 4896 64 64 allPackedRowsLRRRRRL allPackedRowsLRRRRRR

theorem allPackedRowsLRRRR : packedRowBatch 4736 288 = true :=
  packedRowBatch_of_append 4736 160 128 allPackedRowsLRRRRL allPackedRowsLRRRRR

theorem allPackedRowsLRRR : packedRowBatch 4416 608 = true :=
  packedRowBatch_of_append 4416 320 288 allPackedRowsLRRRL allPackedRowsLRRRR

theorem allPackedRowsLRR : packedRowBatch 3776 1248 = true :=
  packedRowBatch_of_append 3776 640 608 allPackedRowsLRRL allPackedRowsLRRR

theorem allPackedRowsLR : packedRowBatch 2528 2496 = true :=
  packedRowBatch_of_append 2528 1248 1248 allPackedRowsLRL allPackedRowsLRR

theorem allPackedRowsL : packedRowBatch 0 5024 = true :=
  packedRowBatch_of_append 0 2528 2496 allPackedRowsLL allPackedRowsLR

theorem allPackedRowsRLLLLLLL : packedRowBatch 5024 64 = true :=
  packedRowBatch_of_append 5024 32 32 greedyRowsFrom5024 greedyRowsFrom5056

theorem allPackedRowsRLLLLLL : packedRowBatch 5024 96 = true :=
  packedRowBatch_of_append 5024 64 32 allPackedRowsRLLLLLLL greedyRowsFrom5088

theorem allPackedRowsRLLLLLR : packedRowBatch 5120 64 = true :=
  packedRowBatch_of_append 5120 32 32 greedyRowsFrom5120 greedyRowsFrom5152

theorem allPackedRowsRLLLLL : packedRowBatch 5024 160 = true :=
  packedRowBatch_of_append 5024 96 64 allPackedRowsRLLLLLL allPackedRowsRLLLLLR

theorem allPackedRowsRLLLLRLL : packedRowBatch 5184 64 = true :=
  packedRowBatch_of_append 5184 32 32 greedyRowsFrom5184 greedyRowsFrom5216

theorem allPackedRowsRLLLLRL : packedRowBatch 5184 96 = true :=
  packedRowBatch_of_append 5184 64 32 allPackedRowsRLLLLRLL greedyRowsFrom5248

theorem allPackedRowsRLLLLRR : packedRowBatch 5280 64 = true :=
  packedRowBatch_of_append 5280 32 32 greedyRowsFrom5280 greedyRowsFrom5312

theorem allPackedRowsRLLLLR : packedRowBatch 5184 160 = true :=
  packedRowBatch_of_append 5184 96 64 allPackedRowsRLLLLRL allPackedRowsRLLLLRR

theorem allPackedRowsRLLLL : packedRowBatch 5024 320 = true :=
  packedRowBatch_of_append 5024 160 160 allPackedRowsRLLLLL allPackedRowsRLLLLR

theorem allPackedRowsRLLLRLLL : packedRowBatch 5344 64 = true :=
  packedRowBatch_of_append 5344 32 32 greedyRowsFrom5344 greedyRowsFrom5376

theorem allPackedRowsRLLLRLL : packedRowBatch 5344 96 = true :=
  packedRowBatch_of_append 5344 64 32 allPackedRowsRLLLRLLL greedyRowsFrom5408

theorem allPackedRowsRLLLRLR : packedRowBatch 5440 64 = true :=
  packedRowBatch_of_append 5440 32 32 greedyRowsFrom5440 greedyRowsFrom5472

theorem allPackedRowsRLLLRL : packedRowBatch 5344 160 = true :=
  packedRowBatch_of_append 5344 96 64 allPackedRowsRLLLRLL allPackedRowsRLLLRLR

theorem allPackedRowsRLLLRRLL : packedRowBatch 5504 64 = true :=
  packedRowBatch_of_append 5504 32 32 greedyRowsFrom5504 greedyRowsFrom5536

theorem allPackedRowsRLLLRRL : packedRowBatch 5504 96 = true :=
  packedRowBatch_of_append 5504 64 32 allPackedRowsRLLLRRLL greedyRowsFrom5568

theorem allPackedRowsRLLLRRR : packedRowBatch 5600 64 = true :=
  packedRowBatch_of_append 5600 32 32 greedyRowsFrom5600 greedyRowsFrom5632

theorem allPackedRowsRLLLRR : packedRowBatch 5504 160 = true :=
  packedRowBatch_of_append 5504 96 64 allPackedRowsRLLLRRL allPackedRowsRLLLRRR

theorem allPackedRowsRLLLR : packedRowBatch 5344 320 = true :=
  packedRowBatch_of_append 5344 160 160 allPackedRowsRLLLRL allPackedRowsRLLLRR

theorem allPackedRowsRLLL : packedRowBatch 5024 640 = true :=
  packedRowBatch_of_append 5024 320 320 allPackedRowsRLLLL allPackedRowsRLLLR

theorem allPackedRowsRLLRLLLL : packedRowBatch 5664 64 = true :=
  packedRowBatch_of_append 5664 32 32 greedyRowsFrom5664 greedyRowsFrom5696

theorem allPackedRowsRLLRLLL : packedRowBatch 5664 96 = true :=
  packedRowBatch_of_append 5664 64 32 allPackedRowsRLLRLLLL greedyRowsFrom5728

theorem allPackedRowsRLLRLLR : packedRowBatch 5760 64 = true :=
  packedRowBatch_of_append 5760 32 32 greedyRowsFrom5760 greedyRowsFrom5792

theorem allPackedRowsRLLRLL : packedRowBatch 5664 160 = true :=
  packedRowBatch_of_append 5664 96 64 allPackedRowsRLLRLLL allPackedRowsRLLRLLR

theorem allPackedRowsRLLRLRLL : packedRowBatch 5824 64 = true :=
  packedRowBatch_of_append 5824 32 32 greedyRowsFrom5824 greedyRowsFrom5856

theorem allPackedRowsRLLRLRL : packedRowBatch 5824 96 = true :=
  packedRowBatch_of_append 5824 64 32 allPackedRowsRLLRLRLL greedyRowsFrom5888

theorem allPackedRowsRLLRLRR : packedRowBatch 5920 64 = true :=
  packedRowBatch_of_append 5920 32 32 greedyRowsFrom5920 greedyRowsFrom5952

theorem allPackedRowsRLLRLR : packedRowBatch 5824 160 = true :=
  packedRowBatch_of_append 5824 96 64 allPackedRowsRLLRLRL allPackedRowsRLLRLRR

theorem allPackedRowsRLLRL : packedRowBatch 5664 320 = true :=
  packedRowBatch_of_append 5664 160 160 allPackedRowsRLLRLL allPackedRowsRLLRLR

theorem allPackedRowsRLLRRLLL : packedRowBatch 5984 64 = true :=
  packedRowBatch_of_append 5984 32 32 greedyRowsFrom5984 greedyRowsFrom6016

theorem allPackedRowsRLLRRLL : packedRowBatch 5984 96 = true :=
  packedRowBatch_of_append 5984 64 32 allPackedRowsRLLRRLLL greedyRowsFrom6048

theorem allPackedRowsRLLRRLR : packedRowBatch 6080 64 = true :=
  packedRowBatch_of_append 6080 32 32 greedyRowsFrom6080 greedyRowsFrom6112

theorem allPackedRowsRLLRRL : packedRowBatch 5984 160 = true :=
  packedRowBatch_of_append 5984 96 64 allPackedRowsRLLRRLL allPackedRowsRLLRRLR

theorem allPackedRowsRLLRRRL : packedRowBatch 6144 64 = true :=
  packedRowBatch_of_append 6144 32 32 greedyRowsFrom6144 greedyRowsFrom6176

theorem allPackedRowsRLLRRRR : packedRowBatch 6208 64 = true :=
  packedRowBatch_of_append 6208 32 32 greedyRowsFrom6208 greedyRowsFrom6240

theorem allPackedRowsRLLRRR : packedRowBatch 6144 128 = true :=
  packedRowBatch_of_append 6144 64 64 allPackedRowsRLLRRRL allPackedRowsRLLRRRR

theorem allPackedRowsRLLRR : packedRowBatch 5984 288 = true :=
  packedRowBatch_of_append 5984 160 128 allPackedRowsRLLRRL allPackedRowsRLLRRR

theorem allPackedRowsRLLR : packedRowBatch 5664 608 = true :=
  packedRowBatch_of_append 5664 320 288 allPackedRowsRLLRL allPackedRowsRLLRR

theorem allPackedRowsRLL : packedRowBatch 5024 1248 = true :=
  packedRowBatch_of_append 5024 640 608 allPackedRowsRLLL allPackedRowsRLLR

theorem allPackedRowsRLRLLLLL : packedRowBatch 6272 64 = true :=
  packedRowBatch_of_append 6272 32 32 greedyRowsFrom6272 greedyRowsFrom6304

theorem allPackedRowsRLRLLLL : packedRowBatch 6272 96 = true :=
  packedRowBatch_of_append 6272 64 32 allPackedRowsRLRLLLLL greedyRowsFrom6336

theorem allPackedRowsRLRLLLR : packedRowBatch 6368 64 = true :=
  packedRowBatch_of_append 6368 32 32 greedyRowsFrom6368 greedyRowsFrom6400

theorem allPackedRowsRLRLLL : packedRowBatch 6272 160 = true :=
  packedRowBatch_of_append 6272 96 64 allPackedRowsRLRLLLL allPackedRowsRLRLLLR

theorem allPackedRowsRLRLLRLL : packedRowBatch 6432 64 = true :=
  packedRowBatch_of_append 6432 32 32 greedyRowsFrom6432 greedyRowsFrom6464

theorem allPackedRowsRLRLLRL : packedRowBatch 6432 96 = true :=
  packedRowBatch_of_append 6432 64 32 allPackedRowsRLRLLRLL greedyRowsFrom6496

theorem allPackedRowsRLRLLRR : packedRowBatch 6528 64 = true :=
  packedRowBatch_of_append 6528 32 32 greedyRowsFrom6528 greedyRowsFrom6560

theorem allPackedRowsRLRLLR : packedRowBatch 6432 160 = true :=
  packedRowBatch_of_append 6432 96 64 allPackedRowsRLRLLRL allPackedRowsRLRLLRR

theorem allPackedRowsRLRLL : packedRowBatch 6272 320 = true :=
  packedRowBatch_of_append 6272 160 160 allPackedRowsRLRLLL allPackedRowsRLRLLR

theorem allPackedRowsRLRLRLLL : packedRowBatch 6592 64 = true :=
  packedRowBatch_of_append 6592 32 32 greedyRowsFrom6592 greedyRowsFrom6624

theorem allPackedRowsRLRLRLL : packedRowBatch 6592 96 = true :=
  packedRowBatch_of_append 6592 64 32 allPackedRowsRLRLRLLL greedyRowsFrom6656

theorem allPackedRowsRLRLRLR : packedRowBatch 6688 64 = true :=
  packedRowBatch_of_append 6688 32 32 greedyRowsFrom6688 greedyRowsFrom6720

theorem allPackedRowsRLRLRL : packedRowBatch 6592 160 = true :=
  packedRowBatch_of_append 6592 96 64 allPackedRowsRLRLRLL allPackedRowsRLRLRLR

theorem allPackedRowsRLRLRRLL : packedRowBatch 6752 64 = true :=
  packedRowBatch_of_append 6752 32 32 greedyRowsFrom6752 greedyRowsFrom6784

theorem allPackedRowsRLRLRRL : packedRowBatch 6752 96 = true :=
  packedRowBatch_of_append 6752 64 32 allPackedRowsRLRLRRLL greedyRowsFrom6816

theorem allPackedRowsRLRLRRR : packedRowBatch 6848 64 = true :=
  packedRowBatch_of_append 6848 32 32 greedyRowsFrom6848 greedyRowsFrom6880

theorem allPackedRowsRLRLRR : packedRowBatch 6752 160 = true :=
  packedRowBatch_of_append 6752 96 64 allPackedRowsRLRLRRL allPackedRowsRLRLRRR

theorem allPackedRowsRLRLR : packedRowBatch 6592 320 = true :=
  packedRowBatch_of_append 6592 160 160 allPackedRowsRLRLRL allPackedRowsRLRLRR

theorem allPackedRowsRLRL : packedRowBatch 6272 640 = true :=
  packedRowBatch_of_append 6272 320 320 allPackedRowsRLRLL allPackedRowsRLRLR

theorem allPackedRowsRLRRLLLL : packedRowBatch 6912 64 = true :=
  packedRowBatch_of_append 6912 32 32 greedyRowsFrom6912 greedyRowsFrom6944

theorem allPackedRowsRLRRLLL : packedRowBatch 6912 96 = true :=
  packedRowBatch_of_append 6912 64 32 allPackedRowsRLRRLLLL greedyRowsFrom6976

theorem allPackedRowsRLRRLLR : packedRowBatch 7008 64 = true :=
  packedRowBatch_of_append 7008 32 32 greedyRowsFrom7008 greedyRowsFrom7040

theorem allPackedRowsRLRRLL : packedRowBatch 6912 160 = true :=
  packedRowBatch_of_append 6912 96 64 allPackedRowsRLRRLLL allPackedRowsRLRRLLR

theorem allPackedRowsRLRRLRLL : packedRowBatch 7072 64 = true :=
  packedRowBatch_of_append 7072 32 32 greedyRowsFrom7072 greedyRowsFrom7104

theorem allPackedRowsRLRRLRL : packedRowBatch 7072 96 = true :=
  packedRowBatch_of_append 7072 64 32 allPackedRowsRLRRLRLL greedyRowsFrom7136

theorem allPackedRowsRLRRLRR : packedRowBatch 7168 64 = true :=
  packedRowBatch_of_append 7168 32 32 greedyRowsFrom7168 greedyRowsFrom7200

theorem allPackedRowsRLRRLR : packedRowBatch 7072 160 = true :=
  packedRowBatch_of_append 7072 96 64 allPackedRowsRLRRLRL allPackedRowsRLRRLRR

theorem allPackedRowsRLRRL : packedRowBatch 6912 320 = true :=
  packedRowBatch_of_append 6912 160 160 allPackedRowsRLRRLL allPackedRowsRLRRLR

theorem allPackedRowsRLRRRLLL : packedRowBatch 7232 64 = true :=
  packedRowBatch_of_append 7232 32 32 greedyRowsFrom7232 greedyRowsFrom7264

theorem allPackedRowsRLRRRLL : packedRowBatch 7232 96 = true :=
  packedRowBatch_of_append 7232 64 32 allPackedRowsRLRRRLLL greedyRowsFrom7296

theorem allPackedRowsRLRRRLR : packedRowBatch 7328 64 = true :=
  packedRowBatch_of_append 7328 32 32 greedyRowsFrom7328 greedyRowsFrom7360

theorem allPackedRowsRLRRRL : packedRowBatch 7232 160 = true :=
  packedRowBatch_of_append 7232 96 64 allPackedRowsRLRRRLL allPackedRowsRLRRRLR

theorem allPackedRowsRLRRRRL : packedRowBatch 7392 64 = true :=
  packedRowBatch_of_append 7392 32 32 greedyRowsFrom7392 greedyRowsFrom7424

theorem allPackedRowsRLRRRRR : packedRowBatch 7456 64 = true :=
  packedRowBatch_of_append 7456 32 32 greedyRowsFrom7456 greedyRowsFrom7488

theorem allPackedRowsRLRRRR : packedRowBatch 7392 128 = true :=
  packedRowBatch_of_append 7392 64 64 allPackedRowsRLRRRRL allPackedRowsRLRRRRR

theorem allPackedRowsRLRRR : packedRowBatch 7232 288 = true :=
  packedRowBatch_of_append 7232 160 128 allPackedRowsRLRRRL allPackedRowsRLRRRR

theorem allPackedRowsRLRR : packedRowBatch 6912 608 = true :=
  packedRowBatch_of_append 6912 320 288 allPackedRowsRLRRL allPackedRowsRLRRR

theorem allPackedRowsRLR : packedRowBatch 6272 1248 = true :=
  packedRowBatch_of_append 6272 640 608 allPackedRowsRLRL allPackedRowsRLRR

theorem allPackedRowsRL : packedRowBatch 5024 2496 = true :=
  packedRowBatch_of_append 5024 1248 1248 allPackedRowsRLL allPackedRowsRLR

theorem allPackedRowsRRLLLLLL : packedRowBatch 7520 64 = true :=
  packedRowBatch_of_append 7520 32 32 greedyRowsFrom7520 greedyRowsFrom7552

theorem allPackedRowsRRLLLLL : packedRowBatch 7520 96 = true :=
  packedRowBatch_of_append 7520 64 32 allPackedRowsRRLLLLLL greedyRowsFrom7584

theorem allPackedRowsRRLLLLR : packedRowBatch 7616 64 = true :=
  packedRowBatch_of_append 7616 32 32 greedyRowsFrom7616 greedyRowsFrom7648

theorem allPackedRowsRRLLLL : packedRowBatch 7520 160 = true :=
  packedRowBatch_of_append 7520 96 64 allPackedRowsRRLLLLL allPackedRowsRRLLLLR

theorem allPackedRowsRRLLLRLL : packedRowBatch 7680 64 = true :=
  packedRowBatch_of_append 7680 32 32 greedyRowsFrom7680 greedyRowsFrom7712

theorem allPackedRowsRRLLLRL : packedRowBatch 7680 96 = true :=
  packedRowBatch_of_append 7680 64 32 allPackedRowsRRLLLRLL greedyRowsFrom7744

theorem allPackedRowsRRLLLRR : packedRowBatch 7776 64 = true :=
  packedRowBatch_of_append 7776 32 32 greedyRowsFrom7776 greedyRowsFrom7808

theorem allPackedRowsRRLLLR : packedRowBatch 7680 160 = true :=
  packedRowBatch_of_append 7680 96 64 allPackedRowsRRLLLRL allPackedRowsRRLLLRR

theorem allPackedRowsRRLLL : packedRowBatch 7520 320 = true :=
  packedRowBatch_of_append 7520 160 160 allPackedRowsRRLLLL allPackedRowsRRLLLR

theorem allPackedRowsRRLLRLLL : packedRowBatch 7840 64 = true :=
  packedRowBatch_of_append 7840 32 32 greedyRowsFrom7840 greedyRowsFrom7872

theorem allPackedRowsRRLLRLL : packedRowBatch 7840 96 = true :=
  packedRowBatch_of_append 7840 64 32 allPackedRowsRRLLRLLL greedyRowsFrom7904

theorem allPackedRowsRRLLRLR : packedRowBatch 7936 64 = true :=
  packedRowBatch_of_append 7936 32 32 greedyRowsFrom7936 greedyRowsFrom7968

theorem allPackedRowsRRLLRL : packedRowBatch 7840 160 = true :=
  packedRowBatch_of_append 7840 96 64 allPackedRowsRRLLRLL allPackedRowsRRLLRLR

theorem allPackedRowsRRLLRRLL : packedRowBatch 8000 64 = true :=
  packedRowBatch_of_append 8000 32 32 greedyRowsFrom8000 greedyRowsFrom8032

theorem allPackedRowsRRLLRRL : packedRowBatch 8000 96 = true :=
  packedRowBatch_of_append 8000 64 32 allPackedRowsRRLLRRLL greedyRowsFrom8064

theorem allPackedRowsRRLLRRR : packedRowBatch 8096 64 = true :=
  packedRowBatch_of_append 8096 32 32 greedyRowsFrom8096 greedyRowsFrom8128

theorem allPackedRowsRRLLRR : packedRowBatch 8000 160 = true :=
  packedRowBatch_of_append 8000 96 64 allPackedRowsRRLLRRL allPackedRowsRRLLRRR

theorem allPackedRowsRRLLR : packedRowBatch 7840 320 = true :=
  packedRowBatch_of_append 7840 160 160 allPackedRowsRRLLRL allPackedRowsRRLLRR

theorem allPackedRowsRRLL : packedRowBatch 7520 640 = true :=
  packedRowBatch_of_append 7520 320 320 allPackedRowsRRLLL allPackedRowsRRLLR

theorem allPackedRowsRRLRLLLL : packedRowBatch 8160 64 = true :=
  packedRowBatch_of_append 8160 32 32 greedyRowsFrom8160 greedyRowsFrom8192

theorem allPackedRowsRRLRLLL : packedRowBatch 8160 96 = true :=
  packedRowBatch_of_append 8160 64 32 allPackedRowsRRLRLLLL greedyRowsFrom8224

theorem allPackedRowsRRLRLLR : packedRowBatch 8256 64 = true :=
  packedRowBatch_of_append 8256 32 32 greedyRowsFrom8256 greedyRowsFrom8288

theorem allPackedRowsRRLRLL : packedRowBatch 8160 160 = true :=
  packedRowBatch_of_append 8160 96 64 allPackedRowsRRLRLLL allPackedRowsRRLRLLR

theorem allPackedRowsRRLRLRLL : packedRowBatch 8320 64 = true :=
  packedRowBatch_of_append 8320 32 32 greedyRowsFrom8320 greedyRowsFrom8352

theorem allPackedRowsRRLRLRL : packedRowBatch 8320 96 = true :=
  packedRowBatch_of_append 8320 64 32 allPackedRowsRRLRLRLL greedyRowsFrom8384

theorem allPackedRowsRRLRLRR : packedRowBatch 8416 64 = true :=
  packedRowBatch_of_append 8416 32 32 greedyRowsFrom8416 greedyRowsFrom8448

theorem allPackedRowsRRLRLR : packedRowBatch 8320 160 = true :=
  packedRowBatch_of_append 8320 96 64 allPackedRowsRRLRLRL allPackedRowsRRLRLRR

theorem allPackedRowsRRLRL : packedRowBatch 8160 320 = true :=
  packedRowBatch_of_append 8160 160 160 allPackedRowsRRLRLL allPackedRowsRRLRLR

theorem allPackedRowsRRLRRLLL : packedRowBatch 8480 64 = true :=
  packedRowBatch_of_append 8480 32 32 greedyRowsFrom8480 greedyRowsFrom8512

theorem allPackedRowsRRLRRLL : packedRowBatch 8480 96 = true :=
  packedRowBatch_of_append 8480 64 32 allPackedRowsRRLRRLLL greedyRowsFrom8544

theorem allPackedRowsRRLRRLR : packedRowBatch 8576 64 = true :=
  packedRowBatch_of_append 8576 32 32 greedyRowsFrom8576 greedyRowsFrom8608

theorem allPackedRowsRRLRRL : packedRowBatch 8480 160 = true :=
  packedRowBatch_of_append 8480 96 64 allPackedRowsRRLRRLL allPackedRowsRRLRRLR

theorem allPackedRowsRRLRRRL : packedRowBatch 8640 64 = true :=
  packedRowBatch_of_append 8640 32 32 greedyRowsFrom8640 greedyRowsFrom8672

theorem allPackedRowsRRLRRRR : packedRowBatch 8704 64 = true :=
  packedRowBatch_of_append 8704 32 32 greedyRowsFrom8704 greedyRowsFrom8736

theorem allPackedRowsRRLRRR : packedRowBatch 8640 128 = true :=
  packedRowBatch_of_append 8640 64 64 allPackedRowsRRLRRRL allPackedRowsRRLRRRR

theorem allPackedRowsRRLRR : packedRowBatch 8480 288 = true :=
  packedRowBatch_of_append 8480 160 128 allPackedRowsRRLRRL allPackedRowsRRLRRR

theorem allPackedRowsRRLR : packedRowBatch 8160 608 = true :=
  packedRowBatch_of_append 8160 320 288 allPackedRowsRRLRL allPackedRowsRRLRR

theorem allPackedRowsRRL : packedRowBatch 7520 1248 = true :=
  packedRowBatch_of_append 7520 640 608 allPackedRowsRRLL allPackedRowsRRLR

theorem allPackedRowsRRRLLLLL : packedRowBatch 8768 64 = true :=
  packedRowBatch_of_append 8768 32 32 greedyRowsFrom8768 greedyRowsFrom8800

theorem allPackedRowsRRRLLLL : packedRowBatch 8768 96 = true :=
  packedRowBatch_of_append 8768 64 32 allPackedRowsRRRLLLLL greedyRowsFrom8832

theorem allPackedRowsRRRLLLR : packedRowBatch 8864 64 = true :=
  packedRowBatch_of_append 8864 32 32 greedyRowsFrom8864 greedyRowsFrom8896

theorem allPackedRowsRRRLLL : packedRowBatch 8768 160 = true :=
  packedRowBatch_of_append 8768 96 64 allPackedRowsRRRLLLL allPackedRowsRRRLLLR

theorem allPackedRowsRRRLLRLL : packedRowBatch 8928 64 = true :=
  packedRowBatch_of_append 8928 32 32 greedyRowsFrom8928 greedyRowsFrom8960

theorem allPackedRowsRRRLLRL : packedRowBatch 8928 96 = true :=
  packedRowBatch_of_append 8928 64 32 allPackedRowsRRRLLRLL greedyRowsFrom8992

theorem allPackedRowsRRRLLRR : packedRowBatch 9024 64 = true :=
  packedRowBatch_of_append 9024 32 32 greedyRowsFrom9024 greedyRowsFrom9056

theorem allPackedRowsRRRLLR : packedRowBatch 8928 160 = true :=
  packedRowBatch_of_append 8928 96 64 allPackedRowsRRRLLRL allPackedRowsRRRLLRR

theorem allPackedRowsRRRLL : packedRowBatch 8768 320 = true :=
  packedRowBatch_of_append 8768 160 160 allPackedRowsRRRLLL allPackedRowsRRRLLR

theorem allPackedRowsRRRLRLLL : packedRowBatch 9088 64 = true :=
  packedRowBatch_of_append 9088 32 32 greedyRowsFrom9088 greedyRowsFrom9120

theorem allPackedRowsRRRLRLL : packedRowBatch 9088 96 = true :=
  packedRowBatch_of_append 9088 64 32 allPackedRowsRRRLRLLL greedyRowsFrom9152

theorem allPackedRowsRRRLRLR : packedRowBatch 9184 64 = true :=
  packedRowBatch_of_append 9184 32 32 greedyRowsFrom9184 greedyRowsFrom9216

theorem allPackedRowsRRRLRL : packedRowBatch 9088 160 = true :=
  packedRowBatch_of_append 9088 96 64 allPackedRowsRRRLRLL allPackedRowsRRRLRLR

theorem allPackedRowsRRRLRRLL : packedRowBatch 9248 64 = true :=
  packedRowBatch_of_append 9248 32 32 greedyRowsFrom9248 greedyRowsFrom9280

theorem allPackedRowsRRRLRRL : packedRowBatch 9248 96 = true :=
  packedRowBatch_of_append 9248 64 32 allPackedRowsRRRLRRLL greedyRowsFrom9312

theorem allPackedRowsRRRLRRR : packedRowBatch 9344 64 = true :=
  packedRowBatch_of_append 9344 32 32 greedyRowsFrom9344 greedyRowsFrom9376

theorem allPackedRowsRRRLRR : packedRowBatch 9248 160 = true :=
  packedRowBatch_of_append 9248 96 64 allPackedRowsRRRLRRL allPackedRowsRRRLRRR

theorem allPackedRowsRRRLR : packedRowBatch 9088 320 = true :=
  packedRowBatch_of_append 9088 160 160 allPackedRowsRRRLRL allPackedRowsRRRLRR

theorem allPackedRowsRRRL : packedRowBatch 8768 640 = true :=
  packedRowBatch_of_append 8768 320 320 allPackedRowsRRRLL allPackedRowsRRRLR

theorem allPackedRowsRRRRLLLL : packedRowBatch 9408 64 = true :=
  packedRowBatch_of_append 9408 32 32 greedyRowsFrom9408 greedyRowsFrom9440

theorem allPackedRowsRRRRLLL : packedRowBatch 9408 96 = true :=
  packedRowBatch_of_append 9408 64 32 allPackedRowsRRRRLLLL greedyRowsFrom9472

theorem allPackedRowsRRRRLLR : packedRowBatch 9504 64 = true :=
  packedRowBatch_of_append 9504 32 32 greedyRowsFrom9504 greedyRowsFrom9536

theorem allPackedRowsRRRRLL : packedRowBatch 9408 160 = true :=
  packedRowBatch_of_append 9408 96 64 allPackedRowsRRRRLLL allPackedRowsRRRRLLR

theorem allPackedRowsRRRRLRLL : packedRowBatch 9568 64 = true :=
  packedRowBatch_of_append 9568 32 32 greedyRowsFrom9568 greedyRowsFrom9600

theorem allPackedRowsRRRRLRL : packedRowBatch 9568 96 = true :=
  packedRowBatch_of_append 9568 64 32 allPackedRowsRRRRLRLL greedyRowsFrom9632

theorem allPackedRowsRRRRLRR : packedRowBatch 9664 64 = true :=
  packedRowBatch_of_append 9664 32 32 greedyRowsFrom9664 greedyRowsFrom9696

theorem allPackedRowsRRRRLR : packedRowBatch 9568 160 = true :=
  packedRowBatch_of_append 9568 96 64 allPackedRowsRRRRLRL allPackedRowsRRRRLRR

theorem allPackedRowsRRRRL : packedRowBatch 9408 320 = true :=
  packedRowBatch_of_append 9408 160 160 allPackedRowsRRRRLL allPackedRowsRRRRLR

theorem allPackedRowsRRRRRLLL : packedRowBatch 9728 64 = true :=
  packedRowBatch_of_append 9728 32 32 greedyRowsFrom9728 greedyRowsFrom9760

theorem allPackedRowsRRRRRLL : packedRowBatch 9728 96 = true :=
  packedRowBatch_of_append 9728 64 32 allPackedRowsRRRRRLLL greedyRowsFrom9792

theorem allPackedRowsRRRRRLR : packedRowBatch 9824 64 = true :=
  packedRowBatch_of_append 9824 32 32 greedyRowsFrom9824 greedyRowsFrom9856

theorem allPackedRowsRRRRRL : packedRowBatch 9728 160 = true :=
  packedRowBatch_of_append 9728 96 64 allPackedRowsRRRRRLL allPackedRowsRRRRRLR

theorem allPackedRowsRRRRRRL : packedRowBatch 9888 64 = true :=
  packedRowBatch_of_append 9888 32 32 greedyRowsFrom9888 greedyRowsFrom9920

theorem allPackedRowsRRRRRRR : packedRowBatch 9952 47 = true :=
  packedRowBatch_of_append 9952 32 15 greedyRowsFrom9952 greedyRowsFrom9984

theorem allPackedRowsRRRRRR : packedRowBatch 9888 111 = true :=
  packedRowBatch_of_append 9888 64 47 allPackedRowsRRRRRRL allPackedRowsRRRRRRR

theorem allPackedRowsRRRRR : packedRowBatch 9728 271 = true :=
  packedRowBatch_of_append 9728 160 111 allPackedRowsRRRRRL allPackedRowsRRRRRR

theorem allPackedRowsRRRR : packedRowBatch 9408 591 = true :=
  packedRowBatch_of_append 9408 320 271 allPackedRowsRRRRL allPackedRowsRRRRR

theorem allPackedRowsRRR : packedRowBatch 8768 1231 = true :=
  packedRowBatch_of_append 8768 640 591 allPackedRowsRRRL allPackedRowsRRRR

theorem allPackedRowsRR : packedRowBatch 7520 2479 = true :=
  packedRowBatch_of_append 7520 1248 1231 allPackedRowsRRL allPackedRowsRRR

theorem allPackedRowsR : packedRowBatch 5024 4975 = true :=
  packedRowBatch_of_append 5024 2496 2479 allPackedRowsRL allPackedRowsRR

theorem allPackedRows : packedRowBatch 0 9999 = true :=
  packedRowBatch_of_append 0 5024 4975 allPackedRowsL allPackedRowsR

theorem packedRowValid_all {i : ℕ} (hi : i < 9999) : packedRowValid i = true := by
  have h := allPackedRows
  unfold packedRowBatch at h
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hi⟩)
