module

-- Core Foundations & Bounded Verification
public import Collatz.Basic
public import Collatz.Core
public import Collatz.CycleBounds
public import Collatz.BoundedCheck

-- Descent, Sieve Certificates & Natural Density
public import Collatz.Terras
public import Collatz.Density
public import Collatz.MinimalCounterexample
public import Collatz.SieveCert
public import Collatz.FastBoundedCheck
public import Collatz.DeepCycleBound

-- 2-Adic Dynamics & Logarithmic Density / Tao's 3-Adic Walk
public import Collatz.TwoAdic
public import Collatz.LogDensity

-- Unconditional Cycle Exclusions & Effective Linear Forms in Logarithms
public import Collatz.FareyCycles
public import Collatz.SturmianCycles
public import Collatz.Steiner
public import Collatz.MCycles
public import Collatz.NearSturmianCycles
public import Collatz.ZeroEstimate
public import Collatz.RealInterpDet
public import Collatz.Log23CF
public import Collatz.LinearFormLog
public import Collatz.MCycleFiniteness
public import Collatz.DeepMCycles

-- Terence Tao (2019 / 2022) Theorem 1.1: Almost All Collatz Orbits Are Almost Bounded
public import Collatz.TaoReduction
public import Collatz.TaoFourier
public import Collatz.TaoSection2
public import Collatz.TaoProp114
public import Collatz.TaoProp117
public import Collatz.TaoProp108
public import Collatz.TaoLemma42
public import Collatz.TaoTheorem11

-- Computability & Formalized Mathematical Barriers
public import Collatz.Barriers
public import Collatz.TagSystem
public import Collatz.CounterexampleMaps

-- Record Krasikov–Lagarias ReachesOne Lower Bounds & Effective Stopping-Time Equality
public import Collatz.StoppingTimeEquality
public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert

-- Divergence Trichotomy, Universal Basins & Krasikov–Tao Operator Duality
public import Collatz.TaoDivergence
public import Collatz.TaoCycleBounds
public import Collatz.UniversalBasin
public import Collatz.KrasikovOperator
public import Collatz.KrasikovTaoDuality

-- Rhin (1987) Effective Irrationality Measure (κ = 13.3) & Post-Rhin Cycle Exclusions
public import Collatz.ChebyshevLcm
public import Collatz.CycleAmplitudeComplexity
public import Collatz.RhinIntegral
public import Collatz.RhinLog23
public import Collatz.CycleAmplitudeStrip
public import Collatz.PostRhinMCycles
public import Collatz.PostRhinComplexityEntropy

-- Unconditional Tao Remark 1.16 Natural Density, Weak-L² Pushforward & Superpolynomial Savings
public import Collatz.TaoProp117Theta
public import Collatz.TaoSumCondMixing
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoNaturalDensity
public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoQuantNaturalDensity
