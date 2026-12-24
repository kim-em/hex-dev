/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

/-!
Site-wide visual theme for the `HexManual` Verso site.

The theme layers green-and-orange accents over the default Verso stylesheet:
green (`#2d6a4f`) for structure (headings, ToC, header bar) and orange
(`#e76f51`) for interaction (links on hover, current ToC entry, prev/next).
It is injected as a single `<style>` element into every page's `<head>` via
`config.extraHead` (see `Main.lean`); nothing here depends on the document
content, so it applies uniformly across the whole site.

The colour scheme is adapted from the Formal Frontier
`Sutherland-NumberTheory-verso` course notes.
-/

namespace HexManual.Theme

/-- The CSS for the site-wide theme, injected verbatim into each page's `<head>`. -/
def css : String :=
"/* === Hex manual: custom theme === */
/* Green and orange accents over the default Verso theme */

:root {
  /* Headings */
  --verso-structure-color: #2d6a4f;

  /* TOC sidebar */
  --verso-toc-background-color: #f0f7f2;

  /* Selection highlight */
  --verso-selected-color: #fde8d0;

  /* Code syntax highlighting */
  --verso-code-keyword-color: #2d6a4f;
  --verso-code-const-color: #5a4a3a;
}

/* ===== Header bar ===== */
header {
  background: linear-gradient(135deg, #2d6a4f 0%, #3a7d5c 100%) !important;
  box-shadow: 0 2px 8px rgba(45, 106, 79, 0.3) !important;
}
.header-title, .header-title h1 {
  color: white !important;
}
/* Verso keeps the title on one line; below the width at which Verso centres it,
   end a title too long for the header with an ellipsis instead of running it off
   the edge of the screen. Just above that width, a very long title can still run
   past the edge, as it does in Verso's own layout. */
@container header-title (width < 1212px) {
  .header-title h1 {
    overflow: hidden;
    text-overflow: ellipsis;
  }
}

/* ===== Section headings ===== */
h1, h2, h3 {
  color: #2d6a4f;
}

/* Keep figures within the reading column on narrow screens. */
main img {
  max-width: 100%;
  height: auto;
}

/* ===== Links ===== */
a {
  color: #40916c;
}
a:hover {
  color: #e76f51;
}

/* ===== TOC sidebar ===== */
#toc .split-toc .title a {
  color: #2d6a4f;
}
#toc .split-toc .title .current a {
  color: #e76f51;
  font-weight: bold;
}

/* ===== Prev/next navigation ===== */
.prev-next-buttons a {
  color: #e76f51 !important;
  font-weight: 600;
}
.prev-next-buttons a:hover {
  color: #d45a3a !important;
}
.prev-next-buttons .arrow {
  color: #e76f51;
}

/* ===== Definition / Theorem / Lemma boxes ===== */

/* Definitions: green accent */
section:has(> h2[id*='Definition']) {
  background: #f5faf7;
  border-left: 4px solid #2d6a4f;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Definition']) > h2 {
  margin-top: 0.3rem;
}

/* Theorems and Propositions: orange accent */
section:has(> h2[id*='Theorem']),
section:has(> h2[id*='Proposition']) {
  background: #fef6f0;
  border-left: 4px solid #e76f51;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Theorem']) > h2,
section:has(> h2[id*='Proposition']) > h2 {
  margin-top: 0.3rem;
  color: #c05630;
}

/* Lemmas and Corollaries: muted green accent */
section:has(> h2[id*='Lemma']),
section:has(> h2[id*='Corollary']) {
  background: #f7faf5;
  border-left: 4px solid #74b49b;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Lemma']) > h2,
section:has(> h2[id*='Corollary']) > h2 {
  margin-top: 0.3rem;
}

/* Examples: warm neutral accent */
section:has(> h2[id*='Example']) {
  background: #faf9f6;
  border-left: 4px solid #c9b99a;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Example']) > h2 {
  margin-top: 0.3rem;
  color: #8a7a5a;
}

/* Remarks: subtle grey */
section:has(> h2[id*='Remark']) {
  background: #f8f8f8;
  border-left: 4px solid #b0b0b0;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Remark']) > h2 {
  margin-top: 0.3rem;
  color: #666;
}

/* ===== Lean code blocks: more separation from prose ===== */
code.hl.lean.block {
  background: #fef8f0 !important;
  border-left: 3px solid #40916c;
  padding: 0.75rem 1rem !important;
  border-radius: 4px;
  display: block;
  margin: 1.5rem 0;
  box-shadow: 0 1px 3px rgba(0,0,0,0.06);
  font-size: 0.88em;
}

/* Doc comments in code blocks */
.doc-comment.token {
  color: #40916c !important;
}

/* ===== Display math breathing room ===== */
code.math.display {
  display: block;
  margin: 1.2rem 0;
}

/* ===== QED symbol: right-aligned ===== */
.qed-square {
  float: right;
  margin-left: 1em;
}

/* ===== Inline code ===== */
code.math.inline, code.math.display {
  color: #3a3a3a;
}

/* ===== Permalink widget ===== */
.permalink-widget a {
  color: #b7d4c0 !important;
}
.permalink-widget a:hover {
  color: #e76f51 !important;
}

/* ===== Search box ===== */
input[type='search'] {
  border-color: #b7d4c0 !important;
}
input[type='search']:focus {
  border-color: #40916c !important;
  outline-color: #40916c;
}

/* ===== Home page title section ===== */
.titlepage {
  text-align: center;
  padding: 2rem 0 1.5rem;
  margin-bottom: 1.5rem;
  border-bottom: 2px solid #e8f0e8;
}
.titlepage h1 {
  font-size: 2.4rem;
  letter-spacing: -0.02em;
  margin-bottom: 0.3rem;
}
.titlepage .authors {
  font-size: 1.15rem;
  color: #666;
  margin-bottom: 1.2rem;
}
.titlepage + p,
.titlepage ~ p {
  max-width: 38rem;
  margin-left: 0;
  margin-right: auto;
  text-align: left;
  color: #444;
  line-height: 1.6;
}

/* Home page Contents heading */
.titlepage ~ section > h2 {
  text-align: left;
  margin-top: 2rem;
}
.titlepage ~ section .section-toc {
  list-style: none;
  padding: 0;
  text-align: left;
}
.titlepage ~ section .section-toc li {
  padding: 0.4rem 0;
}
.titlepage ~ section .section-toc a {
  font-size: 1.1rem;
  font-weight: 500;
}

/* ===== Docstring blocks: distinguish declaration kinds ===== */
/* Verso renders each 'pull the signature and docstring from the code' block as
   a .namedocs box with a .label pill naming the kind ('def', 'theorem',
   'structure', 'type class'). CSS cannot select on that text, so Theme.js tags
   each box with a namedocs--<kind> class; the rules below colour the accent
   stripe and the label pill from that class. */

.namedocs--def {
  border-left: 4px solid #40916c;
  background: #f6faf7;
}
.namedocs--def > .label {
  background: #2d6a4f;
  border-color: #2d6a4f;
  color: #fff;
}

.namedocs--theorem {
  border-left: 4px solid #e76f51;
  background: #fef7f2;
}
.namedocs--theorem > .label {
  background: #c05630;
  border-color: #c05630;
  color: #fff;
}

.namedocs--structure {
  border-left: 4px solid #74b49b;
  background: #f7faf6;
}
.namedocs--structure > .label {
  background: #74b49b;
  border-color: #74b49b;
  color: #fff;
}

.namedocs--type-class {
  border-left: 4px solid #b08cc0;
  background: #faf8fc;
}
.namedocs--type-class > .label {
  background: #8a6a9a;
  border-color: #8a6a9a;
  color: #fff;
}

/* The scroll box the script below puts around each table: a table wider than
   the text column scrolls inside it rather than widening the page, and a table
   that fits keeps its own width and its alignment. */
.tabular-scroll {
  width: fit-content;
  max-width: 100%;
  margin: auto;
  overflow-x: auto;
}
"

/-- Client-side script that tags each docstring box with a `namedocs--<kind>`
class read from its `.label` pill (`def`, `theorem`, `structure`, `type class`),
so the CSS above can colour defs and theorems differently. Pure CSS cannot do
this because the kind lives only in the label's text. It also wraps each table in
a `.tabular-scroll` box, once, and keeps that box keyboard-focusable and labelled
as a region exactly while the table overflows it. -/
def js : String :=
"(function () {
  function tagKinds() {
    document.querySelectorAll('.namedocs').forEach(function (box) {
      var label = box.querySelector(':scope > .label');
      if (!label) return;
      var kind = label.textContent.trim().toLowerCase().split(' ').join('-');
      if (kind) box.classList.add('namedocs--' + kind);
    });
  }
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', tagKinds);
  } else {
    tagKinds();
  }
})();
(function () {
  function mark(box) {
    if (box.scrollWidth > box.clientWidth) {
      box.setAttribute('tabindex', '0');
      box.setAttribute('role', 'region');
      box.setAttribute('aria-label', 'Scrollable table');
    } else {
      box.removeAttribute('tabindex');
      box.removeAttribute('role');
      box.removeAttribute('aria-label');
    }
  }
  function wrapTables() {
    document.querySelectorAll('table.tabular').forEach(function (table) {
      if (table.parentElement.classList.contains('tabular-scroll')) return;
      var box = document.createElement('div');
      box.className = 'tabular-scroll';
      if (table.classList.contains('left-align')) box.style.marginLeft = '0';
      if (table.classList.contains('right-align')) box.style.marginRight = '0';
      table.parentNode.insertBefore(box, table);
      box.appendChild(table);
      mark(box);
      if (window.ResizeObserver) {
        var observer = new ResizeObserver(function () { mark(box); });
        observer.observe(box);
        observer.observe(table);
      } else {
        window.addEventListener('resize', function () { mark(box); });
      }
    });
  }
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', wrapTables);
  } else {
    wrapTables();
  }
})();
"

open Verso.Output in
/-- The theme's `<head>` contributions for `config.extraHead`: the stylesheet
plus the script (kind tags and table scroll boxes). `Html.raw` emits them verbatim, keeping CSS
combinators like `>` and `:has(...)` (and the script's `<`-free source) intact. -/
def head : Array Html :=
  #[.element "style" #[] (.raw css),
    .element "script" #[] (.raw js)]

end HexManual.Theme
