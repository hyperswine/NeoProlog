# Infera brand assets

The **Recursive Spiral (I4C)** is Infera's primary mark. The angular paths
shrink toward a shared centre. The full mark includes the fine guides; the
small editor glyph keeps the two paths and centre point.

| Use | Light background | Dark background |
| --- | --- | --- |
| Mark and outlined wordmark | [Light lockup](i4c-lockup-light.svg) | [Dark lockup](i4c-lockup-dark.svg) |
| Standalone mark | [Light mark](i4c-mark-light.svg) | [Dark mark](i4c-mark-dark.svg) |
| 16 px file glyph | [Light glyph](../../lsp/icons/infera-light.svg) | [Dark glyph](../../lsp/icons/infera-dark.svg) |

The lockups use outlines, so they don't require an installed font. Leave
clear space around the spiral and keep it upright. Use the glyph for small
editor labels instead of shrinking the full mark.

The [editor badge source](infera-editor-badge.svg) uses the same small mark.
Its [256 px PNG](../../lsp/icons/infera-extension.png) is the VS Code
extension listing icon. Regenerate it from this directory with:

```sh
inkscape infera-editor-badge.svg --export-filename=../../lsp/icons/infera-extension.png
```
