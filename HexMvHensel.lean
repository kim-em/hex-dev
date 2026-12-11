/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module


public import HexMvHensel.Hom
public import HexMvHensel.Shift
public import HexMvHensel.Modulus
public import HexMvHensel.Uni
public import HexMvHensel.Diophantine
public import HexMvHensel.Seed
public import HexMvHensel.Cert
public import HexMvHensel.Frame
public import HexMvHensel.Products
public import HexMvHensel.Prefix
public import HexMvHensel.Box
public import HexMvHensel.Lift
public import HexMvHensel.Unique
public import HexMvHensel.Fiber
public import HexMvHensel.Reduced
public import HexMvHensel.Complete

public section

/-!
Multivariate Hensel lifting infrastructure.

The current module exposes the complete checked multivariate Hensel lift:
coordinates and modulus arithmetic, univariate and multivariate correction
solvers, seeding and validation, stagewise lifting, reconstruction, and the
independent certificate checker, and conditional completeness and uniqueness
contracts with an executable shifted-factor coefficient bound.
-/
