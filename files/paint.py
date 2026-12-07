#!/usr/bin/env python3.12
# -*- coding: utf-8 -*-
"""Paint (PaintLinux) - PySide6 / WinUI 3 görünümlü katmanlı resim düzenleyici."""

from array import array
from collections import deque
import json
import math
import os
import random
import sys
import tempfile
import zipfile
from types import SimpleNamespace

from PySide6.QtCore import (QBuffer, QByteArray, QEvent, QIODevice, QLineF, QLocale,
                            QMimeData, QObject, QPoint, QPointF, QRect, QRectF,
                            QSettings, QSize, Qt, QThread, QTimer, QUrl,
                            Signal)
from PySide6.QtGui import (QAction, QActionGroup, QBrush, QColor,
                           QConicalGradient, QDesktopServices, QFont,
                           QFontMetrics, QGuiApplication, QIcon, QImage,
                           QImageWriter, QKeySequence, QPainter, QPainterPath,
                           QPalette, QPen, QPixmap, QPolygonF, QTransform)
from PySide6.QtWidgets import (QAbstractItemView, QApplication, QButtonGroup,
                               QCheckBox, QColorDialog, QComboBox, QDialog,
                               QDialogButtonBox, QDoubleSpinBox, QFileDialog,
                               QFontComboBox, QFormLayout, QFrame,
                               QGraphicsDropShadowEffect, QGridLayout,
                               QHBoxLayout, QLabel, QLineEdit, QListWidget,
                               QListWidgetItem, QMainWindow, QMenu,
                               QMessageBox, QPlainTextEdit, QProgressBar,
                               QPushButton, QRadioButton, QScrollArea,
                               QSizePolicy, QSlider, QSpinBox, QSplitter,
                               QToolButton, QToolTip, QVBoxLayout, QWidget,
                               QWidgetAction)

try:
    from PySide6.QtPrintSupport import QPrintDialog, QPrinter
    HAVE_PRINT = True
except Exception:  # pragma: no cover
    HAVE_PRINT = False

try:
    from PySide6.QtSvg import QSvgRenderer
    HAVE_SVG = True
except Exception:  # pragma: no cover
    QSvgRenderer = None
    HAVE_SVG = False

# Chromium (QtWebEngine) - gömülü AI paneli için. Yoksa panel tarayıcıya yönlendirir.
try:
    from PySide6.QtWebEngineCore import (QWebEnginePage, QWebEngineProfile,
                                         QWebEngineSettings)
    from PySide6.QtWebEngineWidgets import QWebEngineView
    HAVE_WEB = True
except Exception:  # pragma: no cover
    QWebEnginePage = QWebEngineProfile = QWebEngineSettings = None
    QWebEngineView = None
    HAVE_WEB = False

try:
    import numpy as np
    import onnxruntime as ort
    HAVE_ORT = True
except Exception:  # pragma: no cover
    try:
        import numpy as np
    except Exception:
        np = None
    ort = None
    HAVE_ORT = False

# --------------------------------------------------------------------------
# 1. Sabitler
# --------------------------------------------------------------------------
APP_NAME = "Paint"
FMT = QImage.Format.Format_ARGB32_Premultiplied
TRANSPARENT = QColor(0, 0, 0, 0)
MARGIN = 10          # tuvalin sol/üst boşluğu (boyut tutamaçları da burada)
PAD = 28             # tuvalin sağ/alt boşluğu (boyut tutamaçları için)
HANDLE = 7
ZOOM_LEVELS = [0.125, 0.25, 0.5, 0.75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16]
SIZES = [1, 2, 3, 5, 8, 12, 16, 24, 32, 48]
UNDO_LIMIT = 40
ROT_OFFSET = 26      # döndürme tutamacının çerçeveden uzaklığı (ekran pikseli)
INTERNAL_CLIP_MIME = "application/x-paintlinux-image"

try:
    _BASE_DIR = os.path.dirname(os.path.abspath(__file__))
except Exception:
    _BASE_DIR = os.getcwd()
DEFAULT_ONNX_MODEL = os.path.join(_BASE_DIR, "model.onnx")

PALETTE_1 = ["#000000", "#7f7f7f", "#880015", "#ed1c24", "#ff7f27",
             "#fff200", "#22b14c", "#00a2e8", "#3f48cc", "#a349a4"]
PALETTE_2 = ["#ffffff", "#c3c3c3", "#d0d0d0", "#ffaec9", "#ffc90e",
             "#efe4b0", "#b5e61d", "#99d9ea", "#7092be", "#c8bfe7"]

SHAPES = [("line", "Line"), ("curve", "Curve"), ("oval", "Oval"),
          ("rect", "Rectangle"), ("rounded", "Rounded rectangle"),
          ("polygon", "Polygon"), ("triangle", "Triangle"),
          ("rtriangle", "Right triangle"), ("diamond", "Diamond"),
          ("pentagon", "Pentagon"), ("hexagon", "Hexagon"),
          ("arrow_r", "Right arrow"), ("arrow_l", "Left arrow"),
          ("arrow_u", "Up arrow"), ("arrow_d", "Down arrow"),
          ("star4", "Four-point star"), ("star5", "Five-point star"),
          ("star6", "Six-point star"),
          ("callout_round", "Rounded rectangular callout"),
          ("callout_oval", "Oval callout"), ("callout_cloud", "Cloud callout"),
          ("heart", "Heart"), ("lightning", "Lightning")]

BRUSHES = [("brush", "Brush"), ("calli1", "Calligraphy brush 1"),
           ("calli2", "Calligraphy brush 2"), ("airbrush", "Airbrush"),
           ("oil", "Oil brush"), ("crayon", "Crayon"), ("marker", "Marker"),
           ("natpencil", "Natural pencil"), ("watercolor", "Watercolor brush")]
BUFFERED = {"marker": 0.5, "oil": 0.65, "watercolor": 0.3}

DEFAULT_AI_SERVICES = [
    {"name": "Gemini", "url": "https://gemini.google.com/app"},
    {"name": "Copilot", "url": "https://copilot.microsoft.com/"},
]
LANGUAGES = [("tr", "Türkçe"), ("en", "English"), ("ar", "العربية")]
ACCENTS = {  # ad: (açık tema, koyu tema)
    "blue": ("#0067c0", "#4cc2ff"),
    "teal": ("#00717f", "#4fd6e6"),
    "green": ("#0f7b0f", "#6ccb5f"),
    "purple": ("#7a43b6", "#c5a3ff"),
    "pink": ("#c30052", "#ff8cbf"),
    "orange": ("#b84a00", "#ffa24d"),
}

# --------------------------------------------------------------------------
# 1b. Dil (TR / EN / AR)  -  İngilizce metin anahtardır, çeviri tabloları ayrı.
# --------------------------------------------------------------------------
LANG = "en"
TR = {
    'Anti-Aliasing: when off, edges are not smoothed (Fill tool stays crisp).\nNew shapes and texts keep the AA state they were added with.': 'Kenar yumuşatma: Kapalıyken kenarlar yumuşatılmaz (Dolgu aracı net çalışır).\nYeni şekil ve yazılar eklendikleri andaki durumu korur.',
    'Cut': 'Kes',
    'Copy': 'Kopyala',
    'Paste': 'Yapıştır',
    'Delete': 'Sil',
    'Crop to selection': 'Seçime kırp',
    'Invert colors': 'Renkleri ters çevir',
    'Rotate / flip': 'Döndür / Çevir',
    'Rotate right 90°': 'Sağa 90° döndür',
    'Rotate left 90°': 'Sola 90° döndür',
    'Rotate 180°': '180° döndür',
    'Flip horizontal': 'Yatay çevir',
    'Flip vertical': 'Dikey çevir',
    'Delete & fill selection': 'Seçimi sil ve doldur',
    'Remove background in selection': 'Seçimde arka planı kaldır',
    'Deselect': 'Seçimi kaldır',
    'Resize and skew': 'Yeniden boyutlandır ve eğ',
    'Percentage': 'Yüzde',
    'Pixels': 'Piksel',
    'Maintain aspect ratio': 'En-boy oranını koru',
    'Horizontal:': 'Yatay:',
    'Vertical:': 'Dikey:',
    'Skew horizontal:': 'Yatay eğim:',
    'Skew vertical:': 'Dikey eğim:',
    'Image properties': 'Resim özellikleri',
    'File:': 'Dosya:',
    'Layers:': 'Katmanlar:',
    'Width:': 'Genişlik:',
    'Height:': 'Yükseklik:',
    'Close': 'Kapat',
    'ONNX Runtime: ready': 'ONNX Runtime: hazır',
    'ONNX Runtime: not installed (classic mode)': 'ONNX Runtime: kurulu değil (klasik mod)',
    'No mask / depth map yet': 'Henüz maske / derinlik haritası yok',
    'Choose ONNX model…': 'ONNX modeli seç…',
    'Invert': 'Ters çevir',
    'Input size:': 'Giriş boyutu:',
    'Normalization:': 'Normalizasyon:',
    'Mask threshold:': 'Maske eşiği:',
    'Edge softness:': 'Kenar yumuşatma:',
    'Generate AI mask': 'AI maskesi üret',
    'Load mask/depth…': 'Maske/derinlik yükle…',
    'Classic map': 'Klasik harita',
    'Make layer': 'Katman yap',
    'Remove background': 'Arka planı kaldır',
    'Choose U²-Netp or MODNet ONNX model': 'U²-Netp veya MODNet ONNX modeli seç',
    'Generating AI mask...': 'AI maskesi üretiliyor...',
    'Mask generation failed': 'Maske üretimi başarısız',
    'Choose mask / depth map': 'Maske / derinlik haritası seç',
    'AI service': 'AI hizmeti',
    'Back': 'Geri',
    'Forward': 'İleri',
    'Reload': 'Yenile',
    'Open in browser': 'Tarayıcıda aç',
    'Paste into canvas': 'Tuvale yapıştır',
    'Pastes the image you copied in the browser onto the canvas': 'Tarayıcıda kopyaladığın görseli tuvale yapıştırır',
    'Copy canvas': 'Tuvali kopyala',
    'Copies the whole canvas so you can paste it into the AI chat': 'Tüm tuvali kopyalar; AI sohbetine yapıştırabilirsin',
    'Auto-paste images copied here': 'Burada kopyalanan görselleri otomatik yapıştır',
    'Canvas copied': 'Tuval kopyalandı',
    'Appearance': 'Görünüm',
    'Theme': 'Tema',
    'Accent color': 'Vurgu rengi',
    'Interface font': 'Arayüz yazı tipi',
    'Font size': 'Yazı boyutu',
    'Language': 'Dil',
    'Interface language': 'Arayüz dili',
    'Arabic switches the whole layout to right-to-left.': 'Arapça seçilince tüm yerleşim sağdan sola döner.',
    'Layout': 'Yerleşim',
    'Ribbon position': 'Şerit konumu',
    'Size panel side': 'Boyut paneli tarafı',
    'Layers panel side': 'Katman paneli tarafı',
    'Show group labels': 'Grup başlıklarını göster',
    'Compact ribbon (smaller icons)': 'Kompakt şerit (küçük ikonlar)',
    'AI web services': 'AI web hizmetleri',
    'Name': 'Ad',
    'Add': 'Ekle',
    'Remove': 'Kaldır',
    'Reset': 'Sıfırla',
    'AI mask (ONNX)': 'AI maskesi (ONNX)',
    'Open AI mask panel': 'AI maske panelini aç',
    'Reset all settings': 'Tüm ayarları sıfırla',
    'Reset all settings to their defaults?': 'Tüm ayarlar varsayılana döndürülsün mü?',
    'New': 'Yeni',
    'Open…': 'Aç…',
    'Save': 'Kaydet',
    'Save as…': 'Farklı kaydet…',
    'Print…': 'Yazdır…',
    'Image properties…': 'Resim özellikleri…',
    'Paste from file…': 'Dosyadan yapıştır…',
    'Exit': 'Çıkış',
    'Undo': 'Geri al',
    'Redo': 'Yinele',
    'Select all': 'Tümünü seç',
    'Perspective Warp': 'Perspektif çarpıtma',
    'Perspective Warp: distorts a selection, shape or text by dragging its 4 corners.': 'Perspektif çarpıtma: seçimi, şekli veya yazıyı 4 köşeden çekiştirerek çarpıtır.',
    'Resize and skew…': 'Yeniden boyutlandır ve eğ…',
    'Zoom in': 'Yakınlaştır',
    'Zoom out': 'Uzaklaştır',
    'Zoom 100%': '%100 yakınlaştır',
    'Fit to window': 'Pencereye sığdır',
    'Gridlines': 'Izgara çizgileri',
    'Status bar': 'Durum çubuğu',
    'Layers': 'Katmanlar',
    'Full screen': 'Tam ekran',
    'Settings': 'Ayarlar',
    'AI image generation': 'AI ile görsel üretimi',
    'Opens Gemini / Copilot / your own AI sites inside the app': 'Gemini / Copilot / kendi AI sitelerini uygulamanın içinde açar',
    'Smart object select': 'Akıllı nesne seç',
    'Delete object & fill': 'Nesneyi sil ve doldur',
    'Content-aware expand': 'İçerik duyarlı genişlet',
    'AI mask & depth': 'AI maske ve derinlik',
    'Rectangular selection': 'Dikdörtgen seçim',
    'Free-form selection': 'Serbest seçim',
    'Pencil': 'Kalem',
    'Fill with color': 'Renkle doldur',
    'Text': 'Yazı',
    'Eraser': 'Silgi',
    'Color picker': 'Renk seçici',
    'Magnifier': 'Büyüteç',
    'Brushes': 'Fırçalar',
    'Shapes': 'Şekiller',
    '+ is clockwise, − is counter-clockwise.\nApplies to the edited shape, else the selection, else the whole image.': '+ değer saat yönünde, − değer saat yönünün tersine.\nDüzenlenen şekle, yoksa seçili alana, yoksa tüm resme uygulanır.',
    'Apply': 'Uygula',
    'Outline (primary color): none / solid / custom brush': 'Anahat (ana renk): yok / düz / özel fırça',
    'Fill (secondary color): none / solid / custom brush': 'Dolgu (yan renk): yok / düz / özel fırça',
    'Size': 'Boyut',
    'Primary color (line / foreground)': 'Ana renk (çizgi / ön plan)',
    'Secondary color (fill / background)': 'Yan renk (iç dolgu / arka plan)',
    'Edit colors': 'Renkleri düzenle',
    'Opaque background': 'Opak arka plan',
    'Brush': 'Fırça',
    'Opacity': 'Opaklık',
    'Untitled': 'Adsız',
    'The image is larger than the canvas.\nDo you want to enlarge the canvas?': 'Görsel tuvalden büyük.\nTuvali büyütmek ister misin?',
    'Please select an object first to remove and fill.': 'Önce silinip doldurulacak nesneyi seçmelisin.',
    'AI mask & background removal': 'AI maske ve arka plan kaldırma',
    'model.onnx (not found)': 'model.onnx (bulunamadı)',
    '256 px (fast)': '256 px (hızlı)',
    '320 px (balanced)': '320 px (dengeli)',
    '384 px (detailed)': '384 px (detaylı)',
    'Ready': 'Hazır',
    'Mask ready': 'Maske hazır',
    'Error': 'Hata',
    'Error while generating the AI mask:': 'AI maskesi üretilirken hata oluştu:',
    'Could not open this image.': 'Bu görsel açılamadı.',
    'Mask loaded': 'Maske yüklendi',
    'Classic map ready': 'Klasik harita hazır',
    'Starting...': 'Başlatılıyor...',
    'Done': 'Tamamlandı',
    'Error while removing the background:': 'Arka plan kaldırılırken hata oluştu:',
    "Clipboard has no image. Use 'Copy image' in the AI page first.": "Panoda görsel yok. Önce AI sayfasında 'Görseli kopyala'yı kullan.",
    'No model loaded': 'Model yüklenmedi',
    'Use system setting': 'Sistem ayarını kullan',
    'Light': 'Açık',
    'Dark': 'Koyu',
    'File': 'Dosya',
    'Edit': 'Düzen',
    'View': 'Görünüm',
    'Clipboard': 'Pano',
    'Custom angle:': 'Özel açı:',
    'Image': 'Resim',
    'AI tools': 'AI araçları',
    'Tools': 'Araçlar',
    'None': 'Yok',
    'Solid': 'Düz',
    'Outline': 'Anahat',
    'Fill': 'Dolgu',
    'Shape style': 'Şekil stili',
    'Edges': 'Kenar',
    'Colors': 'Renkler',
    'AI': 'AI',
    'Warp': 'Warp',
    'Cursor position': 'İmleç konumu',
    'Selection size': 'Seçim boyutu',
    'Canvas size': 'Tuval boyutu',
    'Show size / opacity sliders': 'Boyut / opaklık sürgülerini göster',
    'Collapse size / opacity sliders': 'Boyut / opaklık sürgülerini küçült',
    'New layer': 'Yeni katman',
    'Duplicate layer': 'Katmanı çoğalt',
    'Move up': 'Yukarı taşı',
    'Move down': 'Aşağı taşı',
    'Merge down': 'Aşağıyla birleştir',
    'Delete layer': 'Katmanı sil',
    'All files': 'Tüm dosyalar',
    'Do you want to save changes to %s?': '%s dosyasındaki değişiklikler kaydedilsin mi?',
    'Not a valid layered .paint archive.': 'Geçerli bir katmanlı .paint arşivi değil.',
    'An AI job is still running. Please wait for it to finish.': 'Bir AI işi hâlâ çalışıyor. Bitmesini bekle.',
    '(not saved)': '(kaydedilmedi)',
    'White (255) = keep foreground, dark (0) = remove background.': 'Açık (255) = ön plan (tut), koyu (0) = arka plan (sil).',
    'Cancelled (document changed)': 'İptal edildi (belge değişti)',
    "Use the 'Open in browser' button meanwhile.": "Bu arada 'Tarayıcıda aç' düğmesini kullanabilirsin.",
    'Paint Layer File': 'Paint katman dosyası',
    'Layer data is empty.': 'Katman verisi boş.',
    'Could not save the file:': 'Dosya kaydedilemedi:',
    "To run an ONNX model you need the 'numpy' and 'onnxruntime' packages.": "ONNX modeli çalıştırmak için 'numpy' ve 'onnxruntime' paketleri gerekir.",
    'Could not load the ONNX model:': 'ONNX modeli yüklenemedi:',
    'Blue': 'Mavi',
    'Teal': 'Turkuaz',
    'Green': 'Yeşil',
    'Purple': 'Mor',
    'Pink': 'Pembe',
    'Orange': 'Turuncu',
    'Top': 'Üst',
    'Bottom': 'Alt',
    'Left': 'Sol',
    'Right': 'Sağ',
    'Images': 'Resimler',
    'QtWebEngine (Chromium) is not installed.': 'QtWebEngine (Chromium) kurulu değil.',
    'The file could not be opened.': 'Dosya açılamadı.',
    'Missing layer file': 'Eksik katman dosyası',
    'Could not read layer image': 'Katman görseli okunamadı',
    'Line': 'Çizgi',
    'Curve': 'Eğri',
    'Oval': 'Oval',
    'Rectangle': 'Dikdörtgen',
    'Rounded rectangle': 'Yuvarlak köşeli dikdörtgen',
    'Polygon': 'Çokgen',
    'Triangle': 'Üçgen',
    'Right triangle': 'Dik üçgen',
    'Diamond': 'Eşkenar dörtgen',
    'Pentagon': 'Beşgen',
    'Hexagon': 'Altıgen',
    'Right arrow': 'Sağ ok',
    'Left arrow': 'Sol ok',
    'Up arrow': 'Yukarı ok',
    'Down arrow': 'Aşağı ok',
    'Four-point star': 'Dört köşeli yıldız',
    'Five-point star': 'Beş köşeli yıldız',
    'Six-point star': 'Altı köşeli yıldız',
    'Rounded rectangular callout': 'Yuvarlak dikdörtgen balon',
    'Oval callout': 'Oval balon',
    'Cloud callout': 'Bulut balon',
    'Heart': 'Kalp',
    'Lightning': 'Yıldırım',
    'Calligraphy brush 1': 'Kaligrafi fırçası 1',
    'Calligraphy brush 2': 'Kaligrafi fırçası 2',
    'Airbrush': 'Sprey',
    'Oil brush': 'Yağlıboya fırçası',
    'Crayon': 'Pastel boya',
    'Marker': 'Keçeli kalem',
    'Natural pencil': 'Doğal kalem',
    'Watercolor brush': 'Suluboya fırçası',
    'Applying mask...': 'Maske uygulanıyor...',
    'Applying existing mask...': 'Mevcut maske uygulanıyor...',
    'Preparing classic map...': 'Klasik harita hazırlanıyor...',
    'Drag to move the text': 'Yazıyı taşımak için sürükle',
    'The ONNX model is not loaded.': 'ONNX modeli yüklü değil.',
    'onnxruntime and numpy are not installed.': 'onnxruntime ve numpy kurulu değil.',
}
AR = {
    'Anti-Aliasing: when off, edges are not smoothed (Fill tool stays crisp).\nNew shapes and texts keep the AA state they were added with.': 'تنعيم الحواف: عند الإيقاف لا تُنعَّم الحواف (تبقى أداة التعبئة حادّة).\nتحتفظ الأشكال والنصوص الجديدة بحالة التنعيم عند إضافتها.',
    'Cut': 'قص',
    'Copy': 'نسخ',
    'Paste': 'لصق',
    'Delete': 'حذف',
    'Crop to selection': 'اقتصاص إلى التحديد',
    'Invert colors': 'عكس الألوان',
    'Rotate / flip': 'تدوير / قلب',
    'Rotate right 90°': 'تدوير 90° لليمين',
    'Rotate left 90°': 'تدوير 90° لليسار',
    'Rotate 180°': 'تدوير 180°',
    'Flip horizontal': 'قلب أفقي',
    'Flip vertical': 'قلب رأسي',
    'Delete & fill selection': 'حذف التحديد وملؤه',
    'Remove background in selection': 'إزالة الخلفية في التحديد',
    'Deselect': 'إلغاء التحديد',
    'Resize and skew': 'تغيير الحجم والإمالة',
    'Percentage': 'نسبة مئوية',
    'Pixels': 'بكسل',
    'Maintain aspect ratio': 'الحفاظ على نسبة العرض إلى الارتفاع',
    'Horizontal:': 'أفقي:',
    'Vertical:': 'رأسي:',
    'Skew horizontal:': 'إمالة أفقية:',
    'Skew vertical:': 'إمالة رأسية:',
    'Image properties': 'خصائص الصورة',
    'File:': 'الملف:',
    'Layers:': 'الطبقات:',
    'Width:': 'العرض:',
    'Height:': 'الارتفاع:',
    'Close': 'إغلاق',
    'ONNX Runtime: ready': 'ONNX Runtime: جاهز',
    'ONNX Runtime: not installed (classic mode)': 'ONNX Runtime: غير مثبّت (الوضع الكلاسيكي)',
    'No mask / depth map yet': 'لا توجد قناع / خريطة عمق بعد',
    'Choose ONNX model…': 'اختيار نموذج ONNX…',
    'Invert': 'عكس',
    'Input size:': 'حجم الإدخال:',
    'Normalization:': 'التطبيع:',
    'Mask threshold:': 'عتبة القناع:',
    'Edge softness:': 'نعومة الحواف:',
    'Generate AI mask': 'إنشاء قناع ذكي',
    'Load mask/depth…': 'تحميل قناع/عمق…',
    'Classic map': 'خريطة كلاسيكية',
    'Make layer': 'إنشاء طبقة',
    'Remove background': 'إزالة الخلفية',
    'Choose U²-Netp or MODNet ONNX model': 'اختيار نموذج U²-Netp أو MODNet ONNX',
    'Generating AI mask...': 'جارٍ إنشاء القناع الذكي...',
    'Mask generation failed': 'فشل إنشاء القناع',
    'Choose mask / depth map': 'اختيار قناع / خريطة عمق',
    'AI service': 'خدمة الذكاء الاصطناعي',
    'Back': 'رجوع',
    'Forward': 'تقدّم',
    'Reload': 'إعادة تحميل',
    'Open in browser': 'فتح في المتصفح',
    'Paste into canvas': 'لصق في اللوحة',
    'Pastes the image you copied in the browser onto the canvas': 'يلصق الصورة التي نسختها من المتصفح في اللوحة',
    'Copy canvas': 'نسخ اللوحة',
    'Copies the whole canvas so you can paste it into the AI chat': 'ينسخ اللوحة كاملة لتلصقها في محادثة الذكاء الاصطناعي',
    'Auto-paste images copied here': 'لصق الصور المنسوخة هنا تلقائيًا',
    'Canvas copied': 'تم نسخ اللوحة',
    'Appearance': 'المظهر',
    'Theme': 'السمة',
    'Accent color': 'لون التمييز',
    'Interface font': 'خط الواجهة',
    'Font size': 'حجم الخط',
    'Language': 'اللغة',
    'Interface language': 'لغة الواجهة',
    'Arabic switches the whole layout to right-to-left.': 'عند اختيار العربية تنقلب الواجهة كلها من اليمين إلى اليسار.',
    'Layout': 'التخطيط',
    'Ribbon position': 'موضع الشريط',
    'Size panel side': 'جانب لوحة الحجم',
    'Layers panel side': 'جانب لوحة الطبقات',
    'Show group labels': 'إظهار عناوين المجموعات',
    'Compact ribbon (smaller icons)': 'شريط مضغوط (أيقونات أصغر)',
    'AI web services': 'خدمات الذكاء الاصطناعي على الويب',
    'Name': 'الاسم',
    'Add': 'إضافة',
    'Remove': 'إزالة',
    'Reset': 'إعادة تعيين',
    'AI mask (ONNX)': 'القناع الذكي (ONNX)',
    'Open AI mask panel': 'فتح لوحة القناع الذكي',
    'Reset all settings': 'إعادة تعيين كل الإعدادات',
    'Reset all settings to their defaults?': 'هل تريد إعادة كل الإعدادات إلى الافتراضي؟',
    'New': 'جديد',
    'Open…': 'فتح…',
    'Save': 'حفظ',
    'Save as…': 'حفظ باسم…',
    'Print…': 'طباعة…',
    'Image properties…': 'خصائص الصورة…',
    'Paste from file…': 'لصق من ملف…',
    'Exit': 'خروج',
    'Undo': 'تراجع',
    'Redo': 'إعادة',
    'Select all': 'تحديد الكل',
    'Perspective Warp': 'تشويه المنظور',
    'Perspective Warp: distorts a selection, shape or text by dragging its 4 corners.': 'تشويه المنظور: يشوّه التحديد أو الشكل أو النص بسحب زواياه الأربع.',
    'Resize and skew…': 'تغيير الحجم والإمالة…',
    'Zoom in': 'تكبير',
    'Zoom out': 'تصغير',
    'Zoom 100%': 'تكبير 100%',
    'Fit to window': 'ملاءمة النافذة',
    'Gridlines': 'خطوط الشبكة',
    'Status bar': 'شريط الحالة',
    'Layers': 'الطبقات',
    'Full screen': 'ملء الشاشة',
    'Settings': 'الإعدادات',
    'AI image generation': 'إنشاء الصور بالذكاء الاصطناعي',
    'Opens Gemini / Copilot / your own AI sites inside the app': 'يفتح Gemini / Copilot / مواقعك الخاصة داخل التطبيق',
    'Smart object select': 'تحديد كائن ذكي',
    'Delete object & fill': 'حذف الكائن وملؤه',
    'Content-aware expand': 'توسيع واعٍ بالمحتوى',
    'AI mask & depth': 'القناع الذكي والعمق',
    'Rectangular selection': 'تحديد مستطيل',
    'Free-form selection': 'تحديد حر',
    'Pencil': 'قلم رصاص',
    'Fill with color': 'تعبئة باللون',
    'Text': 'نص',
    'Eraser': 'ممحاة',
    'Color picker': 'منتقي الألوان',
    'Magnifier': 'مكبّرة',
    'Brushes': 'الفُرَش',
    'Shapes': 'الأشكال',
    '+ is clockwise, − is counter-clockwise.\nApplies to the edited shape, else the selection, else the whole image.': 'القيمة الموجبة باتجاه عقارب الساعة والسالبة عكسها.\nتُطبَّق على الشكل المحرَّر، وإلا التحديد، وإلا الصورة كلها.',
    'Apply': 'تطبيق',
    'Outline (primary color): none / solid / custom brush': 'الحد (اللون الأساسي): بلا / صلب / فرشاة مخصصة',
    'Fill (secondary color): none / solid / custom brush': 'التعبئة (اللون الثانوي): بلا / صلب / فرشاة مخصصة',
    'Size': 'الحجم',
    'Primary color (line / foreground)': 'اللون الأساسي (الخط / المقدمة)',
    'Secondary color (fill / background)': 'اللون الثانوي (التعبئة / الخلفية)',
    'Edit colors': 'تحرير الألوان',
    'Opaque background': 'خلفية معتمة',
    'Brush': 'فرشاة',
    'Opacity': 'التعتيم',
    'Untitled': 'بدون عنوان',
    'The image is larger than the canvas.\nDo you want to enlarge the canvas?': 'الصورة أكبر من اللوحة.\nهل تريد تكبير اللوحة؟',
    'Please select an object first to remove and fill.': 'حدّد الكائن أولًا لحذفه وملئه.',
    'AI mask & background removal': 'القناع الذكي وإزالة الخلفية',
    'model.onnx (not found)': 'model.onnx (غير موجود)',
    '256 px (fast)': '256 بكسل (سريع)',
    '320 px (balanced)': '320 بكسل (متوازن)',
    '384 px (detailed)': '384 بكسل (مفصّل)',
    'Ready': 'جاهز',
    'Mask ready': 'القناع جاهز',
    'Error': 'خطأ',
    'Error while generating the AI mask:': 'حدث خطأ أثناء إنشاء القناع الذكي:',
    'Could not open this image.': 'تعذّر فتح هذه الصورة.',
    'Mask loaded': 'تم تحميل القناع',
    'Classic map ready': 'الخريطة الكلاسيكية جاهزة',
    'Starting...': 'جارٍ البدء...',
    'Done': 'تم',
    'Error while removing the background:': 'حدث خطأ أثناء إزالة الخلفية:',
    "Clipboard has no image. Use 'Copy image' in the AI page first.": 'لا توجد صورة في الحافظة. استخدم «نسخ الصورة» في صفحة الذكاء الاصطناعي أولًا.',
    'No model loaded': 'لم يتم تحميل نموذج',
    'Use system setting': 'استخدام إعداد النظام',
    'Light': 'فاتح',
    'Dark': 'داكن',
    'File': 'ملف',
    'Edit': 'تحرير',
    'View': 'عرض',
    'Clipboard': 'الحافظة',
    'Custom angle:': 'زاوية مخصصة:',
    'Image': 'الصورة',
    'AI tools': 'أدوات الذكاء الاصطناعي',
    'Tools': 'الأدوات',
    'None': 'بلا',
    'Solid': 'صلب',
    'Outline': 'الحد',
    'Fill': 'التعبئة',
    'Shape style': 'نمط الشكل',
    'Edges': 'الحواف',
    'Colors': 'الألوان',
    'AI': 'ذكاء',
    'Warp': 'تشويه',
    'Cursor position': 'موضع المؤشر',
    'Selection size': 'حجم التحديد',
    'Canvas size': 'حجم اللوحة',
    'Show size / opacity sliders': 'إظهار منزلقات الحجم / التعتيم',
    'Collapse size / opacity sliders': 'طيّ منزلقات الحجم / التعتيم',
    'New layer': 'طبقة جديدة',
    'Duplicate layer': 'تكرار الطبقة',
    'Move up': 'نقل لأعلى',
    'Move down': 'نقل لأسفل',
    'Merge down': 'دمج للأسفل',
    'Delete layer': 'حذف الطبقة',
    'All files': 'كل الملفات',
    'Do you want to save changes to %s?': 'هل تريد حفظ التغييرات في %s؟',
    'Not a valid layered .paint archive.': 'ليس أرشيف .paint متعدد الطبقات صالحًا.',
    'An AI job is still running. Please wait for it to finish.': 'ما زالت مهمة ذكاء اصطناعي قيد التشغيل. انتظر حتى تنتهي.',
    '(not saved)': '(غير محفوظ)',
    'White (255) = keep foreground, dark (0) = remove background.': 'أبيض (255) = المقدمة (يُحتفظ بها)، داكن (0) = الخلفية (تُزال).',
    'Cancelled (document changed)': 'أُلغي (تغيّر المستند)',
    "Use the 'Open in browser' button meanwhile.": 'يمكنك في الأثناء استخدام زر «فتح في المتصفح».',
    'Paint Layer File': 'ملف طبقات Paint',
    'Layer data is empty.': 'بيانات الطبقات فارغة.',
    'Could not save the file:': 'تعذّر حفظ الملف:',
    "To run an ONNX model you need the 'numpy' and 'onnxruntime' packages.": "لتشغيل نموذج ONNX تحتاج إلى حزمتي 'numpy' و 'onnxruntime'.",
    'Could not load the ONNX model:': 'تعذّر تحميل نموذج ONNX:',
    'Blue': 'أزرق',
    'Teal': 'فيروزي',
    'Green': 'أخضر',
    'Purple': 'بنفسجي',
    'Pink': 'وردي',
    'Orange': 'برتقالي',
    'Top': 'أعلى',
    'Bottom': 'أسفل',
    'Left': 'يسار',
    'Right': 'يمين',
    'Images': 'الصور',
    'QtWebEngine (Chromium) is not installed.': 'QtWebEngine (Chromium) غير مثبّت.',
    'The file could not be opened.': 'تعذّر فتح الملف.',
    'Missing layer file': 'ملف طبقة مفقود',
    'Could not read layer image': 'تعذّرت قراءة صورة الطبقة',
    'Line': 'خط',
    'Curve': 'منحنى',
    'Oval': 'بيضاوي',
    'Rectangle': 'مستطيل',
    'Rounded rectangle': 'مستطيل مستدير الزوايا',
    'Polygon': 'مضلع',
    'Triangle': 'مثلث',
    'Right triangle': 'مثلث قائم',
    'Diamond': 'معيّن',
    'Pentagon': 'خماسي',
    'Hexagon': 'سداسي',
    'Right arrow': 'سهم أيمن',
    'Left arrow': 'سهم أيسر',
    'Up arrow': 'سهم لأعلى',
    'Down arrow': 'سهم لأسفل',
    'Four-point star': 'نجمة رباعية',
    'Five-point star': 'نجمة خماسية',
    'Six-point star': 'نجمة سداسية',
    'Rounded rectangular callout': 'فقاعة مستطيلة مستديرة',
    'Oval callout': 'فقاعة بيضاوية',
    'Cloud callout': 'فقاعة سحابية',
    'Heart': 'قلب',
    'Lightning': 'صاعقة',
    'Calligraphy brush 1': 'فرشاة الخط 1',
    'Calligraphy brush 2': 'فرشاة الخط 2',
    'Airbrush': 'رذاذ',
    'Oil brush': 'فرشاة زيتية',
    'Crayon': 'قلم تلوين شمعي',
    'Marker': 'قلم تظليل',
    'Natural pencil': 'قلم رصاص طبيعي',
    'Watercolor brush': 'فرشاة مائية',
    'Applying mask...': 'جارٍ تطبيق القناع...',
    'Applying existing mask...': 'جارٍ تطبيق القناع الحالي...',
    'Preparing classic map...': 'جارٍ تحضير الخريطة الكلاسيكية...',
    'Drag to move the text': 'اسحب لتحريك النص',
    'The ONNX model is not loaded.': 'لم يتم تحميل نموذج ONNX.',
    'onnxruntime and numpy are not installed.': 'onnxruntime و numpy غير مثبّتين.',
}


def set_language(code):
    global LANG
    LANG = code if code in ("tr", "en", "ar") else "en"


def _(s):
    """Arayüz metnini seçili dile çevirir (bulunamazsa İngilizce kalır)."""
    if LANG == "tr":
        return TR.get(s, s)
    if LANG == "ar":
        return AR.get(s, s)
    return s


def default_language():
    try:
        code = QLocale.system().name().split("_")[0].lower()
    except Exception:
        code = "en"
    return code if code in ("tr", "ar") else "en"


# --------------------------------------------------------------------------
# 1c. Tema (WinUI 3 renkleri) + QSS
# --------------------------------------------------------------------------
TH = SimpleNamespace()
UI_FONT = SimpleNamespace(family="", size=10)


def make_theme(dark, accent="blue"):
    acc = ACCENTS.get(accent, ACCENTS["blue"])[1 if dark else 0]
    t = SimpleNamespace()
    t.dark = bool(dark)
    t.accent = acc
    if dark:
        t.window = "#202020"
        t.ribbon = "#2b2b2b"
        t.surface = "#2c2c2c"
        t.input = "#323232"
        t.canvas_bg = "#1b1b1b"
        t.text = "#f3f3f3"
        t.subtext = "#b4b4b4"
        t.disabled = "#6c6c6c"
        t.border = "#3b3b3b"
        t.border_strong = "#5a5a5a"
        t.hover = "rgba(255,255,255,0.075)"
        t.pressed = "rgba(255,255,255,0.045)"
        t.checked = "rgba(255,255,255,0.11)"
        t.accent_text = "#000000"
        t.thumb_ring = "#454545"
        t.shadow = QColor(0, 0, 0, 130)
    else:
        t.window = "#f3f3f3"
        t.ribbon = "#fbfbfb"
        t.surface = "#ffffff"
        t.input = "#fdfdfd"
        t.canvas_bg = "#e6e6e6"
        t.text = "#1a1a1a"
        t.subtext = "#5f5f5f"
        t.disabled = "#a0a0a0"
        t.border = "#e3e3e3"
        t.border_strong = "#bdbdbd"
        t.hover = "rgba(0,0,0,0.055)"
        t.pressed = "rgba(0,0,0,0.035)"
        t.checked = "rgba(0,0,0,0.085)"
        t.accent_text = "#ffffff"
        t.thumb_ring = "#ffffff"
        t.shadow = QColor(0, 0, 0, 70)
    c = QColor(acc)
    t.accent_soft = "rgba(%d,%d,%d,0.20)" % (c.red(), c.green(), c.blue())
    t.accent_hover = c.lighter(112).name() if dark else c.darker(112).name()
    return t


def build_palette(t):
    pal = QPalette()
    R = QPalette.ColorRole
    G = QPalette.ColorGroup
    pal.setColor(R.Window, QColor(t.window))
    pal.setColor(R.WindowText, QColor(t.text))
    pal.setColor(R.Base, QColor(t.input))
    pal.setColor(R.AlternateBase, QColor(t.surface))
    pal.setColor(R.ToolTipBase, QColor(t.surface))
    pal.setColor(R.ToolTipText, QColor(t.text))
    pal.setColor(R.Text, QColor(t.text))
    pal.setColor(R.Button, QColor(t.surface))
    pal.setColor(R.ButtonText, QColor(t.text))
    pal.setColor(R.BrightText, QColor("#ffffff"))
    pal.setColor(R.Highlight, QColor(t.accent))
    pal.setColor(R.HighlightedText, QColor(t.accent_text))
    pal.setColor(R.Link, QColor(t.accent))
    pal.setColor(R.PlaceholderText, QColor(t.subtext))
    pal.setColor(R.Mid, QColor(t.border_strong))
    pal.setColor(R.Midlight, QColor(t.border))
    pal.setColor(R.Dark, QColor(t.border_strong))
    pal.setColor(R.Light, QColor(t.surface))
    for role in (R.WindowText, R.Text, R.ButtonText):
        pal.setColor(G.Disabled, role, QColor(t.disabled))
    return pal


def build_qss(t, family, size, assets=None):
    """WinUI 3 hissi veren global stil sayfası."""
    fam = ("font-family: '%s', 'Segoe UI Variable', 'Segoe UI', 'Noto Sans', "
           "'Cantarell', sans-serif;" % family.replace("'", "")) if family else ""
    return """
QMainWindow, QDialog { background: %(window)s; color: %(text)s; }
QWidget#hostbg { background: %(canvas_bg)s; }
QScrollArea { background: transparent; border: none; }
QScrollArea > QWidget > QWidget { background: transparent; }
QFrame#ribbon { background: %(ribbon)s; border: none; border-bottom: 1px solid %(border)s; }
QFrame#ribbon[bottom="true"] { border-bottom: none; border-top: 1px solid %(border)s; }
QWidget#headerbar { background: %(ribbon)s; }
QFrame#textbar { background: %(ribbon)s; border: none; border-bottom: 1px solid %(border)s; }
QFrame#sep { background: %(border)s; border: none; max-width: 1px; min-width: 1px; }
QLabel { color: %(text)s; background: transparent; }
QLabel[role="group"] { color: %(subtext)s; font-size: %(pt_small)spt; }
QLabel[role="hint"] { color: %(subtext)s; }
QLabel[role="title"] { font-size: %(pt_title)spt; font-weight: 600; }
QLabel:disabled { color: %(disabled)s; }
QToolTip { background: %(surface)s; color: %(text)s; border: 1px solid %(border_strong)s;
           border-radius: 6px; padding: 5px 8px; }
QStatusBar { background: %(ribbon)s; color: %(subtext)s; border-top: 1px solid %(border)s; }
QStatusBar::item { border: none; }
QStatusBar QLabel { color: %(subtext)s; }

QToolButton { background: transparent; border: 1px solid transparent; border-radius: 5px;
              padding: 3px; color: %(text)s; }
QToolButton:hover { background: %(hover)s; }
QToolButton:pressed { background: %(pressed)s; }
QToolButton:checked { background: %(checked)s; border: 1px solid transparent; }
QToolButton:disabled { color: %(disabled)s; }
QToolButton::menu-indicator { image: none; width: 0px; }
QToolButton[menu_arrow="true"] { padding-right: 3px; }
QToolButton[menu_arrow="true"]::menu-button { border: none; width: 12px; }
QToolButton[flat_text="true"] { padding: 4px 10px; border-radius: 5px; }

QPushButton { background: %(surface)s; color: %(text)s; border: 1px solid %(border_strong)s;
              border-bottom-color: %(border_strong)s; border-radius: 5px; padding: 5px 14px; }
QPushButton:hover { background: %(hover_solid)s; }
QPushButton:pressed { background: %(pressed)s; color: %(subtext)s; }
QPushButton:disabled { color: %(disabled)s; border-color: %(border)s; }
QPushButton[accent="true"] { background: %(accent)s; color: %(accent_text)s; border: 1px solid %(accent)s; }
QPushButton[accent="true"]:hover { background: %(accent_hover)s; border-color: %(accent_hover)s; }
QPushButton[accent="true"]:disabled { background: %(border)s; color: %(disabled)s; border-color: %(border)s; }

QLineEdit, QSpinBox, QDoubleSpinBox, QComboBox, QFontComboBox, QPlainTextEdit#plain {
    background: %(input)s; color: %(text)s; border: 1px solid %(border)s;
    border-bottom: 1px solid %(border_strong)s; border-radius: 5px; padding: 4px 8px;
    selection-background-color: %(accent)s; selection-color: %(accent_text)s; min-height: 18px; }
QLineEdit:focus, QSpinBox:focus, QDoubleSpinBox:focus, QComboBox:focus {
    border-bottom: 2px solid %(accent)s; }
QComboBox::drop-down { border: none; width: 22px; }
QComboBox::down-arrow { image: url(%(a_down)s); width: 12px; height: 12px; margin-right: 6px; }
QComboBox QAbstractItemView { background: %(surface)s; color: %(text)s; border: 1px solid %(border_strong)s;
    border-radius: 6px; padding: 4px; outline: 0; selection-background-color: %(checked)s;
    selection-color: %(text)s; }
QSpinBox::up-button, QSpinBox::down-button, QDoubleSpinBox::up-button, QDoubleSpinBox::down-button {
    width: 18px; border: none; background: transparent; }
QSpinBox::up-arrow, QDoubleSpinBox::up-arrow { image: url(%(a_up)s); width: 9px; height: 9px; }
QSpinBox::down-arrow, QDoubleSpinBox::down-arrow { image: url(%(a_down)s); width: 9px; height: 9px; }

QCheckBox, QRadioButton { color: %(text)s; spacing: 8px; background: transparent; }
QCheckBox:disabled, QRadioButton:disabled { color: %(disabled)s; }
QCheckBox::indicator { width: 16px; height: 16px; border-radius: 4px; border: 1px solid %(border_strong)s;
    background: %(input)s; }
QCheckBox::indicator:checked { background: %(accent)s; border-color: %(accent)s; image: url(%(a_check)s); }
QRadioButton::indicator { width: 16px; height: 16px; border-radius: 9px; border: 1px solid %(border_strong)s;
    background: %(input)s; }
QRadioButton::indicator:checked { background: %(accent)s; border: 4px solid %(input)s; }

QSlider::groove:horizontal { height: 4px; background: %(border_strong)s; border-radius: 2px; }
QSlider::sub-page:horizontal { background: %(accent)s; border-radius: 2px; }
QSlider::add-page:horizontal { background: %(border_strong)s; border-radius: 2px; }
QSlider::handle:horizontal { background: %(accent)s; border: 5px solid %(thumb_ring)s;
    width: 10px; height: 10px; margin: -10px 0; border-radius: 10px; }
QSlider::handle:horizontal:hover { border-width: 4px; }
QSlider::groove:vertical { width: 4px; background: %(border_strong)s; border-radius: 2px; }
QSlider::sub-page:vertical { background: %(border_strong)s; border-radius: 2px; }
QSlider::add-page:vertical { background: %(accent)s; border-radius: 2px; }
QSlider::handle:vertical { background: %(accent)s; border: 5px solid %(thumb_ring)s;
    width: 10px; height: 10px; margin: 0 -10px; border-radius: 10px; }

QProgressBar { background: %(border)s; border: none; border-radius: 3px; height: 6px;
    text-align: center; color: %(subtext)s; }
QProgressBar::chunk { background: %(accent)s; border-radius: 3px; }

QScrollBar:vertical { background: transparent; width: 12px; margin: 2px; }
QScrollBar::handle:vertical { background: %(border_strong)s; border-radius: 3px; min-height: 28px; margin: 0 3px; }
QScrollBar::handle:vertical:hover { background: %(subtext)s; margin: 0 2px; }
QScrollBar:horizontal { background: transparent; height: 12px; margin: 2px; }
QScrollBar::handle:horizontal { background: %(border_strong)s; border-radius: 3px; min-width: 28px; margin: 3px 0; }
QScrollBar::handle:horizontal:hover { background: %(subtext)s; margin: 2px 0; }
QScrollBar::add-line, QScrollBar::sub-line { width: 0; height: 0; background: none; border: none; }
QScrollBar::add-page, QScrollBar::sub-page { background: transparent; }

QMenu { background: %(surface)s; color: %(text)s; border: 1px solid %(border_strong)s;
    border-radius: 8px; padding: 5px; }
QMenu::item { padding: 6px 26px 6px 12px; border-radius: 5px; margin: 1px 2px; }
QMenu::item:selected { background: %(hover_solid)s; color: %(text)s; }
QMenu::item:disabled { color: %(disabled)s; }
QMenu::icon { padding-left: 6px; }
QMenu::separator { height: 1px; background: %(border)s; margin: 5px 8px; }

QListWidget { background: %(input)s; color: %(text)s; border: 1px solid %(border)s; border-radius: 6px;
    outline: 0; padding: 3px; }
QListWidget::item { border-radius: 5px; padding: 3px; }
QListWidget::item:hover { background: %(hover)s; }
QListWidget::item:selected { background: %(accent_soft)s; color: %(text)s; }

QSplitter::handle { background: %(border)s; }
QSplitter::handle:horizontal { width: 1px; }
QGroupBox { border: 1px solid %(border)s; border-radius: 8px; margin-top: 12px; padding-top: 10px; }
QGroupBox::title { subcontrol-origin: margin; left: 10px; padding: 0 4px; color: %(subtext)s; }

QFrame#flyout { background: %(surface)s; border: 1px solid %(border)s; border-radius: 10px; }
QFrame#flyout QLabel { background: transparent; }
QFrame#card { background: %(input)s; border: 1px solid %(border)s; border-radius: 8px; }
QWidget#flyoutbody { background: transparent; }
QPlainTextEdit#plain { padding: 6px; }
""" % dict(
        fam=fam, pt=size, pt_small=max(7, size - 2), pt_title=size + 2,
        window=t.window, ribbon=t.ribbon, surface=t.surface, input=t.input,
        canvas_bg=t.canvas_bg, text=t.text, subtext=t.subtext,
        disabled=t.disabled, border=t.border, border_strong=t.border_strong,
        hover=t.hover, pressed=t.pressed, checked=t.checked,
        accent=t.accent, accent_text=t.accent_text, accent_soft=t.accent_soft,
        accent_hover=t.accent_hover, thumb_ring=t.thumb_ring,
        hover_solid=("#3a3a3a" if t.dark else "#f0f0f0"),
        a_check=(assets or {}).get("check", ""), a_down=(assets or {}).get("down", ""),
        a_up=(assets or {}).get("up", ""))


def _write_assets(t):
    """QSS 'image:' için tema renginde küçük SVG dosyaları üretir."""
    d = os.path.join(tempfile.gettempdir(), "paintlinux_ui_%s" % ("dark" if t.dark else "light"))
    try:
        os.makedirs(d, exist_ok=True)
    except OSError:
        return {}
    def svg(name, body, color):
        path = os.path.join(d, name + ".svg")
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" fill="none" '
                        'stroke="%s" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round">%s</svg>'
                        % (color, body))
        except OSError:
            return ""
        return path.replace("\\", "/")
    return {"check": svg("check", '<path d="M5 12.5l4.5 4.5L19 7.5"/>', t.accent_text),
            "down": svg("down", '<path d="M6 9.5l6 6 6-6"/>', t.subtext),
            "up": svg("up", '<path d="M6 14.5l6-6 6 6"/>', t.subtext)}


def resolve_dark(mode):
    """'system' | 'light' | 'dark' -> koyu mu?"""
    if mode == "dark":
        return True
    if mode == "light":
        return False
    try:
        cs = QGuiApplication.styleHints().colorScheme()
        if cs == Qt.ColorScheme.Dark:
            return True
        if cs == Qt.ColorScheme.Light:
            return False
    except Exception:
        pass
    try:
        return QApplication.palette().color(QPalette.ColorRole.Window).lightness() < 128
    except Exception:
        return False


def apply_app_theme(mode, accent, family, size):
    """Palet + QSS + yazı tipini uygulamaya uygular ve global TH'yi günceller."""
    dark = resolve_dark(mode)
    t = make_theme(dark, accent)
    TH.__dict__.clear()
    TH.__dict__.update(t.__dict__)
    app = QApplication.instance()
    if app is None:
        return t
    try:
        app.setStyle("Fusion")
    except Exception:
        pass
    UI_FONT.family = family or ""
    UI_FONT.size = int(size)
    f = QFont(app.font())
    if family:
        f.setFamily(family)
    f.setPointSize(int(size))
    app.setFont(f)
    app.setPalette(build_palette(t))
    app.setStyleSheet(build_qss(t, family, int(size), _write_assets(t)))
    _ICON_CACHE.clear()
    return t


# --------------------------------------------------------------------------
# 1d. Yumuşak SVG ikon seti (tema rengine göre yeniden boyanır)
# --------------------------------------------------------------------------
_ICON_CACHE = {}
ICON_SVG = {
    "new": '<path d="M6.5 3h7l4.5 4.5V19a2 2 0 0 1-2 2h-9.5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2z"/><path d="M13.5 3v4a1 1 0 0 0 1 1H18"/>',
    "open": '<path d="M3 7.5A2.5 2.5 0 0 1 5.5 5H9l2 2.2h7.5A2.5 2.5 0 0 1 21 9.7v7.8a2.5 2.5 0 0 1-2.5 2.5h-13A2.5 2.5 0 0 1 3 17.5z"/>',
    "save": '<path d="M5.5 3.5h10.8L20.5 7.7V18.5a2 2 0 0 1-2 2h-13a2 2 0 0 1-2-2v-13a2 2 0 0 1 2-2z"/><path d="M7.5 3.5v4.2h7V3.5"/><path d="M7.5 20.5v-6a1 1 0 0 1 1-1h7a1 1 0 0 1 1 1v6"/>',
    "import": '<path d="M12 4v11"/><path d="M7.5 10.8L12 15.2l4.5-4.4"/><path d="M5 19.5h14"/>',
    "print": '<path d="M7 9V4.5a1 1 0 0 1 1-1h8a1 1 0 0 1 1 1V9"/><rect x="3.5" y="9" width="17" height="8" rx="2.2"/><path d="M7 14.5h10v5a1 1 0 0 1-1 1H8a1 1 0 0 1-1-1z"/>',
    "info": '<circle cx="12" cy="12" r="9"/><path d="M12 11v5.2"/><path d="M12 7.9v.1" stroke-width="2"/>',
    "image": '<rect x="3.5" y="4.5" width="17" height="15" rx="2.5"/><circle cx="8.8" cy="9.6" r="1.5"/><path d="M4 17l4.6-4.3a1.6 1.6 0 0 1 2.2 0l2.4 2.3 2-1.8a1.6 1.6 0 0 1 2.1 0L20.5 16"/>',
    "exit": '<path d="M10 4.5H6.5a2 2 0 0 0-2 2v11a2 2 0 0 0 2 2H10"/><path d="M15 8l4 4-4 4"/><path d="M19 12H9.5"/>',
    "undo": '<path d="M9 14.5L4.5 10 9 5.5"/><path d="M4.5 10h9.2a6 6 0 0 1 0 12H10"/>',
    "redo": '<path d="M15 14.5l4.5-4.5L15 5.5"/><path d="M19.5 10h-9.2a6 6 0 0 0 0 12H14"/>',
    "cut": '<circle cx="6.5" cy="6.5" r="2.8"/><circle cx="6.5" cy="17.5" r="2.8"/><path d="M20 4.5L8.6 15.4"/><path d="M14.6 14.6L20 19.5"/><path d="M8.6 8.6L12 12"/>',
    "copy": '<rect x="8.5" y="8.5" width="12" height="12" rx="2.4"/><path d="M5.5 15.5h-.2a1.8 1.8 0 0 1-1.8-1.8V5.3a1.8 1.8 0 0 1 1.8-1.8h8.4a1.8 1.8 0 0 1 1.8 1.8v.2"/>',
    "paste": '<rect x="5" y="4.5" width="14" height="16.5" rx="2.4"/><rect x="8.8" y="2.6" width="6.4" height="3.8" rx="1.4"/>',
    "select": '<rect x="4" y="4" width="16" height="16" rx="2.2" stroke-dasharray="3 2.6"/>',
    "selectall": '<rect x="4" y="4" width="16" height="16" rx="2.2" stroke-dasharray="3 2.6"/><path d="M8.6 12.2l2.5 2.5 4.4-4.9"/>',
    "free": '<path d="M12 4.2c4.6 0 8 1.9 8 4.4s-3.4 4.4-8 4.4-8-1.9-8-4.4 3.4-4.4 8-4.4z" stroke-dasharray="3 2.6"/><path d="M9.2 12.8c-1.3 2-1 4.2 1.2 5.3 1.4.7 3 .2 3.1-1"/>',
    "wand": '<path d="M4.5 19.5L14 10"/><path d="M12.4 8.4l3.2 3.2"/><path d="M16.5 3.5v3.4M14.8 5.2h3.4"/><path d="M19.5 10.5v2.8M18.1 11.9h2.8"/><path d="M8.5 3.8v2.4M7.3 5h2.4"/>',
    "crop": '<path d="M6.5 2.8v12.7a2 2 0 0 0 2 2h12.7"/><path d="M2.8 6.5h12.7a2 2 0 0 1 2 2v12.7"/>',
    "resize": '<path d="M14 4h6v6"/><path d="M20 4l-7.2 7.2"/><path d="M10 20H4v-6"/><path d="M4 20l7.2-7.2"/>',
    "rotate_r": '<path d="M20.5 12a8.5 8.5 0 1 1-2.7-6.2L20.5 8.3"/><path d="M20.5 3.5v4.8h-4.8"/>',
    "rotate_l": '<path d="M3.5 12a8.5 8.5 0 1 0 2.7-6.2L3.5 8.3"/><path d="M3.5 3.5v4.8h4.8"/>',
    "flip_h": '<path d="M12 3.5v17" stroke-dasharray="2.4 2.4"/><path d="M8.3 7.2L3.8 12l4.5 4.8z"/><path d="M15.7 7.2l4.5 4.8-4.5 4.8z"/>',
    "flip_v": '<path d="M3.5 12h17" stroke-dasharray="2.4 2.4"/><path d="M7.2 8.3L12 3.8l4.8 4.5z"/><path d="M7.2 15.7l4.8 4.5 4.8-4.5z"/>',
    "zoom_in": '<circle cx="10.8" cy="10.8" r="6.8"/><path d="M20 20l-4.4-4.4"/><path d="M10.8 8v5.6M8 10.8h5.6"/>',
    "zoom_out": '<circle cx="10.8" cy="10.8" r="6.8"/><path d="M20 20l-4.4-4.4"/><path d="M8 10.8h5.6"/>',
    "search": '<circle cx="10.8" cy="10.8" r="6.8"/><path d="M20 20l-4.4-4.4"/>',
    "fit": '<path d="M4 9V5.8A1.8 1.8 0 0 1 5.8 4H9"/><path d="M15 4h3.2A1.8 1.8 0 0 1 20 5.8V9"/><path d="M20 15v3.2a1.8 1.8 0 0 1-1.8 1.8H15"/><path d="M9 20H5.8A1.8 1.8 0 0 1 4 18.2V15"/><rect x="8.6" y="8.6" width="6.8" height="6.8" rx="1.4"/>',
    "grid": '<rect x="4" y="4" width="16" height="16" rx="2.4"/><path d="M4 9.3h16M4 14.7h16M9.3 4v16M14.7 4v16"/>',
    "layers": '<path d="M12 3.2l8.6 4.6L12 12.4 3.4 7.8z"/><path d="M3.4 12.2L12 16.8l8.6-4.6"/><path d="M3.4 16.2L12 20.8l8.6-4.6"/>',
    "fullscreen": '<path d="M4 9V5.8A1.8 1.8 0 0 1 5.8 4H9M15 4h3.2A1.8 1.8 0 0 1 20 5.8V9M20 15v3.2a1.8 1.8 0 0 1-1.8 1.8H15M9 20H5.8A1.8 1.8 0 0 1 4 18.2V15"/>',
    "pencil": '<path d="M16.2 4.2a2.4 2.4 0 0 1 3.4 3.4L8 19.2l-4.4 1.2L4.8 16z"/><path d="M14.4 6l3.6 3.6"/>',
    "fill": '<path d="M4.6 13.2L11.6 6.2l6.6 6.6-7 7a2.2 2.2 0 0 1-3.1 0l-3.5-3.5a2.2 2.2 0 0 1 0-3.1z"/><path d="M11.6 6.2L8.2 2.8"/><path d="M4.8 14.2h13.2"/><path d="M20.3 15.2c.9 1.3 1.3 2.1 1.3 2.8a1.9 1.9 0 0 1-3.8 0c0-.7.4-1.5 1.3-2.8z" fill="$c"/>',
    "text": '<path d="M5.5 7V5h13v2"/><path d="M12 5v14.5"/><path d="M9 19.5h6"/>',
    "eraser": '<path d="M13.2 4.8a2.2 2.2 0 0 1 3.1 0l3 3a2.2 2.2 0 0 1 0 3.1L11.4 18.8H7.6l-3.4-3.4a2.2 2.2 0 0 1 0-3.1z"/><path d="M8.4 9.6l6 6"/><path d="M11.6 18.8H20"/>',
    "picker": '<path d="M14.4 5.6l4 4"/><path d="M16.6 3.7a2.4 2.4 0 0 1 3.7 3.1l-1.3 1.2-4-4z"/><path d="M14.4 5.6L6.6 13.4a2 2 0 0 0-.5.9l-.7 2.7-1.6 1.6a1.1 1.1 0 0 0 1.6 1.6L7 18.6l2.7-.7c.3-.1.6-.3.9-.5l7.8-7.8"/>',
    "brush": '<path d="M19.4 3.9a2.2 2.2 0 0 1 3 0 2.2 2.2 0 0 1 0 3L13.3 16l-3.4-3.4z" transform="translate(-1.2 .5)"/><path d="M9.6 12.9C6.9 12.4 4.8 14.2 4.8 16.8c0 1.8-.8 2.8-1.8 3.4 3.1 1 8 .3 8-3.4"/>',
    "shapes": '<rect x="3.5" y="10" width="10.5" height="10.5" rx="2.2"/><circle cx="15.5" cy="8.5" r="5"/>',
    "removebg": '<rect x="3.5" y="3.5" width="17" height="17" rx="3" stroke-dasharray="2.6 2.6"/><circle cx="12" cy="9.2" r="2.8"/><path d="M6.8 18.5a5.2 5.2 0 0 1 10.4 0"/>',
    "sparkle": '<path d="M11 3.2l1.9 5.4L18.3 10.5l-5.4 1.9L11 17.8l-1.9-5.4-5.4-1.9 5.4-1.9z"/><path d="M18.5 15.5l.8 2.3 2.2.8-2.2.8-.8 2.3-.8-2.3-2.3-.8 2.3-.8z"/>',
    "expand": '<path d="M3.5 8.5v-4a1 1 0 0 1 1-1h4"/><path d="M15.5 3.5h4a1 1 0 0 1 1 1v4"/><path d="M20.5 15.5v4a1 1 0 0 1-1 1h-4"/><path d="M8.5 20.5h-4a1 1 0 0 1-1-1v-4"/><path d="M9.5 9.5L3.8 3.8M14.5 9.5l5.7-5.7M9.5 14.5l-5.7 5.7M14.5 14.5l5.7 5.7" opacity=".0"/><rect x="8" y="8" width="8" height="8" rx="1.6"/>',
    "depth": '<path d="M3.5 7.5c2.6-2.6 5.4 2.6 8.5 0s5.9 2.6 8.5 0"/><path d="M3.5 12.5c2.6-2.6 5.4 2.6 8.5 0s5.9 2.6 8.5 0"/><path d="M3.5 17.5c2.6-2.6 5.4 2.6 8.5 0s5.9 2.6 8.5 0"/>',
    "warp": '<path d="M5.6 6.4l12.8-2.2-1.2 13.6L4.4 16.2z"/><circle cx="5.6" cy="6.4" r="1.5" fill="$c"/><circle cx="18.4" cy="4.2" r="1.5" fill="$c"/><circle cx="17.2" cy="17.8" r="1.5" fill="$c"/><circle cx="4.4" cy="16.2" r="1.5" fill="$c"/>',
    "settings": '<circle cx="12" cy="12" r="3.1"/><path d="M19.4 14.8a1.6 1.6 0 0 0 .3 1.8l.1.1a1.95 1.95 0 1 1-2.8 2.8l-.1-.1a1.6 1.6 0 0 0-1.8-.3 1.6 1.6 0 0 0-1 1.5v.3a1.95 1.95 0 1 1-3.9 0v-.2a1.6 1.6 0 0 0-1.1-1.5 1.6 1.6 0 0 0-1.8.3l-.1.1a1.95 1.95 0 1 1-2.8-2.8l.1-.1a1.6 1.6 0 0 0 .3-1.8 1.6 1.6 0 0 0-1.5-1h-.3a1.95 1.95 0 1 1 0-3.9h.2a1.6 1.6 0 0 0 1.5-1.1 1.6 1.6 0 0 0-.3-1.8l-.1-.1A1.95 1.95 0 1 1 7 4.1l.1.1a1.6 1.6 0 0 0 1.8.3h.1a1.6 1.6 0 0 0 1-1.5v-.3a1.95 1.95 0 1 1 3.9 0v.2a1.6 1.6 0 0 0 1 1.5 1.6 1.6 0 0 0 1.8-.3l.1-.1a1.95 1.95 0 1 1 2.8 2.8l-.1.1a1.6 1.6 0 0 0-.3 1.8v.1a1.6 1.6 0 0 0 1.5 1h.3a1.95 1.95 0 1 1 0 3.9h-.2a1.6 1.6 0 0 0-1.5 1z"/>',
    "plus": '<path d="M12 5.5v13M5.5 12h13"/>',
    "minus": '<path d="M5.5 12h13"/>',
    "close": '<path d="M6.5 6.5l11 11M17.5 6.5l-11 11"/>',
    "check": '<path d="M5.5 12.5l4.3 4.3L18.5 8"/>',
    "chev_down": '<path d="M6.5 9.5l5.5 5.5 5.5-5.5"/>',
    "chev_left": '<path d="M14.5 6.5L9 12l5.5 5.5"/>',
    "chev_right": '<path d="M9.5 6.5L15 12l-5.5 5.5"/>',
    "arrow_up": '<path d="M12 19V5.5"/><path d="M6.5 10.8L12 5.3l5.5 5.5"/>',
    "arrow_down": '<path d="M12 5v13.5"/><path d="M6.5 13.2l5.5 5.5 5.5-5.5"/>',
    "merge": '<path d="M12 3.5v9"/><path d="M8 9l4 4 4-4"/><rect x="4.5" y="16" width="15" height="4.5" rx="1.6"/>',
    "trash": '<path d="M4.5 7h15"/><path d="M9.5 7V4.8a1 1 0 0 1 1-1h3a1 1 0 0 1 1 1V7"/><path d="M6.5 7l.8 12a1.6 1.6 0 0 0 1.6 1.5h6.2a1.6 1.6 0 0 0 1.6-1.5l.8-12"/><path d="M10 11v6M14 11v6"/>',
    "back": '<path d="M15 5.5L8.5 12l6.5 6.5"/>',
    "forward": '<path d="M9 5.5l6.5 6.5L9 18.5"/>',
    "reload": '<path d="M19.8 12a7.8 7.8 0 1 1-2.3-5.5l2.3 2.2"/><path d="M19.8 4.2v4.5h-4.5"/>',
    "globe": '<circle cx="12" cy="12" r="9"/><path d="M3 12h18"/><path d="M12 3c2.6 2.4 3.9 5.4 3.9 9s-1.3 6.6-3.9 9c-2.6-2.4-3.9-5.4-3.9-9S9.4 5.4 12 3z"/>',
    "link": '<path d="M13.5 4.5h6v6"/><path d="M19.5 4.5l-8 8"/><path d="M17.5 14v4a2 2 0 0 1-2 2h-9a2 2 0 0 1-2-2V9a2 2 0 0 1 2-2h4"/>',
    "size": '<path d="M4 6h16" stroke-width="1"/><path d="M4 11.2h16" stroke-width="2"/><path d="M4 17.5h16" stroke-width="3.6"/>',
    "opacity": '<path d="M12 3.4c3.7 4.3 6.3 7.3 6.3 10.4a6.3 6.3 0 0 1-12.6 0c0-3.1 2.6-6.1 6.3-10.4z"/><path d="M12 8v11.8" opacity=".55"/>',
    "palette": '<path d="M12 3.5a8.5 8.5 0 1 0 0 17c1.4 0 2-.9 2-1.8 0-.5-.2-.9-.5-1.3-.3-.4-.5-.8-.5-1.3 0-1 .8-1.8 1.8-1.8h2.2a3.3 3.3 0 0 0 3.3-3.3C20.3 6.7 16.6 3.5 12 3.5z"/><circle cx="7.8" cy="11.4" r="1" fill="$c"/><circle cx="10.4" cy="7.6" r="1" fill="$c"/><circle cx="14.6" cy="7.6" r="1" fill="$c"/>',
    "language": '<path d="M4 6h9M8.5 4v2"/><path d="M6 6c.4 3 2.6 5.6 5.5 6.8M12 6c-.5 3.4-3.4 6.2-7 7.4"/><path d="M12.5 20l4-9 4 9M13.9 17h5.2"/>',
    "layout": '<rect x="3.5" y="4" width="17" height="16" rx="2.4"/><path d="M3.5 9h17M9.5 9v11"/>',
    "robot": '<rect x="4.5" y="8" width="15" height="11" rx="3"/><path d="M12 8V4.8"/><circle cx="12" cy="3.8" r="1"/><circle cx="9" cy="13" r="1.1" fill="$c"/><circle cx="15" cy="13" r="1.1" fill="$c"/><path d="M2.8 12.5v2.5M21.2 12.5v2.5"/>',
    "reset": '<path d="M4.2 12a7.8 7.8 0 1 0 2.3-5.5L4.2 8.7"/><path d="M4.2 4.2v4.5h4.5"/>',
    "fontsize": '<path d="M3.5 19L8 6l4.5 13"/><path d="M5 14.5h6"/><path d="M15 19l2.6-7 2.4 7"/><path d="M15.9 17h3.6"/>',
    "dots": '<circle cx="5.5" cy="12" r="1.2" fill="$c"/><circle cx="12" cy="12" r="1.2" fill="$c"/><circle cx="18.5" cy="12" r="1.2" fill="$c"/>',
}


def _svg_pixmap(name, color, px, dpr=2.0):
    body = ICON_SVG.get(name)
    if body is None or not HAVE_SVG:
        return None
    svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" fill="none" '
           'stroke="%s" stroke-width="1.5" stroke-linecap="round" '
           'stroke-linejoin="round">%s</svg>' % (color, body.replace("$c", color)))
    r = QSvgRenderer(QByteArray(svg.encode("utf-8")))
    side = int(round(px * dpr))
    pm = QPixmap(side, side)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
    r.render(p, QRectF(0, 0, side, side))
    p.end()
    pm.setDevicePixelRatio(dpr)
    return pm


def ficon(name, px=20, color=None):
    """Tema renginde yumuşak ikon. Kapalı (disabled) hali otomatik soluk üretilir."""
    col = color or getattr(TH, "text", "#1a1a1a")
    key = (name, col, px)
    ic = _ICON_CACHE.get(key)
    if ic is not None:
        return ic
    ic = QIcon()
    pm = _svg_pixmap(name, col, px)
    if pm is None:
        ic = glyph_icon("•", max(16, px))
    else:
        ic.addPixmap(pm, QIcon.Mode.Normal)
        ic.addPixmap(pm, QIcon.Mode.Active)
        dis = _svg_pixmap(name, getattr(TH, "disabled", "#a0a0a0"), px)
        if dis is not None:
            ic.addPixmap(dis, QIcon.Mode.Disabled)
    _ICON_CACHE[key] = ic
    return ic


def _fg():
    return QColor(getattr(TH, "text", "#1a1a1a"))


def color_wheel_icon(px=24):
    pm = QPixmap(px * 2, px * 2)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
    g = QConicalGradient(px, px, 0)
    for i, c in enumerate(("#ff3b30", "#ffcc00", "#34c759", "#00c7be",
                           "#0a84ff", "#bf5af2", "#ff3b30")):
        g.setColorAt(i / 6.0, QColor(c))
    p.setBrush(QBrush(g))
    p.setPen(Qt.PenStyle.NoPen)
    m = px * 0.16
    p.drawEllipse(QRectF(m, m, px * 2 - 2 * m, px * 2 - 2 * m))
    p.setBrush(QColor(getattr(TH, "ribbon", "#ffffff")))
    c = px * 0.42
    p.drawEllipse(QRectF(px - c / 2, px - c / 2, c, c))
    p.end()
    pm.setDevicePixelRatio(2.0)
    return QIcon(pm)


def glyph_icon(ch, size=32):
    pm = QPixmap(size, size)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
    f = QFont()
    f.setPixelSize(int(size * 0.7))
    p.setFont(f)
    p.setPen(_fg())
    p.drawText(pm.rect(), Qt.AlignmentFlag.AlignCenter, ch)
    p.end()
    return QIcon(pm)


def themed(names, glyph):
    for n in names.split(","):
        ic = QIcon.fromTheme(n.strip())
        if not ic.isNull():
            return ic
    return glyph_icon(glyph)


def shape_icon(kind, size=24):
    """Şekil galerisindeki küçük önizleme ikonu."""
    pm = QPixmap(size, size)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
    p.setPen(QPen(_fg(),
                  max(1.0, size / 13.0), Qt.PenStyle.SolidLine,
                  Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
    p.setBrush(Qt.BrushStyle.NoBrush)
    m = size * 0.14
    r = QRectF(m, m, size - 2 * m, size - 2 * m)
    if kind == "line":
        p.drawLine(QPointF(m, size - m), QPointF(size - m, m))
    elif kind == "curve":
        path = QPainterPath(QPointF(m, size - m))
        path.cubicTo(QPointF(m, m), QPointF(size - m, size - m),
                     QPointF(size - m, m))
        p.drawPath(path)
    elif kind == "polygon":
        p.drawPolygon(QPolygonF([QPointF(m + 1, size - m), QPointF(m, size * .4),
                                 QPointF(size * .5, m), QPointF(size - m, size * .45),
                                 QPointF(size - m - 2, size - m)]))
    else:
        p.drawPath(shape_path(kind, r))
    p.end()
    return QIcon(pm)


def brush_icon(kind, size=24):
    pm = QPixmap(size, size)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
    fg = _fg()
    rng = random.Random(101 + sum(ord(c) for c in kind))

    a = QPointF(size * 0.2, size * 0.8)
    b = QPointF(size * 0.8, size * 0.2)
    s = max(2.0, size * 0.14)

    if kind == "brush":
        p.setPen(QPen(fg, s, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(a, b)
    elif kind in ("calli1", "calli2"):
        d = QPointF(s * 0.8, -s * 0.8) if kind == "calli1" else QPointF(s * 0.8, s * 0.8)
        p.setPen(QPen(fg, 1))
        p.setBrush(QBrush(fg))
        p.drawPolygon(QPolygonF([a + d, a - d, b - d, b + d]))
    elif kind == "airbrush":
        r = size * 0.28
        c = QPointF(size * 0.5, size * 0.5)
        for _ in range(45):
            ang = rng.random() * 2 * math.pi
            rad = r * math.sqrt(rng.random())
            col = QColor(fg)
            col.setAlphaF(rng.uniform(0.25, 0.9))
            p.setPen(QPen(col, 1.1))
            p.drawPoint(QPointF(c.x() + math.cos(ang) * rad, c.y() + math.sin(ang) * rad))
    elif kind == "crayon":
        p.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 190), s * 1.1,
                     Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(a, b)
        for _ in range(35):
            col = QColor(fg)
            col.setAlphaF(rng.uniform(0.3, 0.9))
            p.setPen(QPen(col, 1.4))
            p.drawPoint(rng.randint(3, size - 4), rng.randint(3, size - 4))
    elif kind == "natpencil":
        p.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 170), max(1.2, s * 0.6),
                     Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(a, b)
        for _ in range(25):
            col = QColor(fg)
            col.setAlphaF(rng.uniform(0.2, 0.75))
            p.setPen(QPen(col, 1.0))
            p.drawPoint(rng.randint(4, size - 5), rng.randint(4, size - 5))
    elif kind == "marker":
        p.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 165), s * 1.4,
                     Qt.PenStyle.SolidLine, Qt.PenCapStyle.SquareCap))
        p.drawLine(a, b)
    elif kind == "oil":
        p.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 220), s * 1.45,
                     Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(a, b)
    elif kind == "watercolor":
        c = QColor(fg)
        c.setAlphaF(0.35)
        p.setBrush(QBrush(c))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(QPointF(size * 0.5, size * 0.5), size * 0.34, size * 0.28)
        p.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 150), max(1.5, s * 0.8),
                     Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(a, b)

    p.end()
    return QIcon(pm)
    
def solve_homography(src_pts, dst_pts):
    """4 noktadan 3x3 perspektif matrisi (düz liste, 9 eleman). dst ~ H * src.
    Dejenere (tekil) durumda None döner."""
    M = []
    for (x, y), (X, Y) in zip(src_pts, dst_pts):
        M.append([x, y, 1.0, 0.0, 0.0, 0.0, -X * x, -X * y, X])
        M.append([0.0, 0.0, 0.0, x, y, 1.0, -Y * x, -Y * y, Y])
    n = 8
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[piv][c]) < 1e-10:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0.0:
                f = M[r][c]
                M[r] = [p - f * q for p, q in zip(M[r], M[c])]
    return [M[i][8] for i in range(8)] + [1.0]


def apply_homography(h, x, y):
    w = h[6] * x + h[7] * y + h[8]
    if abs(w) < 1e-12:
        return None
    return ((h[0] * x + h[1] * y + h[2]) / w, (h[3] * x + h[4] * y + h[5]) / w)


def warp_quad_image(src_img, quad_pts, aa=False):
    """src_img'in dikdörtgenini, quad_pts (tl, tr, br, bl) dörtgenine GERÇEK perspektif
    (homografi) dönüşümüyle çarpıtır. Dönen: (QImage, QPoint ofset)."""
    src = src_img.convertToFormat(FMT)
    sw, sh = src.width(), src.height()
    if sw <= 0 or sh <= 0 or len(quad_pts) != 4:
        return src.copy(), QPoint(0, 0)

    min_x = math.floor(min(p.x() for p in quad_pts))
    max_x = math.ceil(max(p.x() for p in quad_pts))
    min_y = math.floor(min(p.y() for p in quad_pts))
    max_y = math.ceil(max(p.y() for p in quad_pts))
    dw = max(1, int(max_x - min_x))
    dh = max(1, int(max_y - min_y))
    if dw * dh > 36_000_000:           # aşırı büyük çıktıyı engelle
        return src.copy(), QPoint(0, 0)

    out = QImage(dw, dh, FMT)
    out.fill(TRANSPARENT)

    dst_local = [(p.x() - min_x, p.y() - min_y) for p in quad_pts]
    src_rect = [(0.0, 0.0), (float(sw), 0.0), (float(sw), float(sh)), (0.0, float(sh))]
    # hedef -> kaynak (ters eşleme)
    h = solve_homography(dst_local, src_rect)
    if h is None:
        return out, QPoint(min_x, min_y)

    cx = sum(p[0] for p in dst_local) / 4.0
    cy = sum(p[1] for p in dst_local) / 4.0
    wc = h[6] * cx + h[7] * cy + h[8]
    sgn = 1.0 if wc >= 0 else -1.0

    if np is not None:
        sbpl = src.bytesPerLine() // 4
        src32 = np.frombuffer(memoryview(src.bits()).cast("B"),
                              dtype=np.uint32).reshape(sh, sbpl)
        obpl = out.bytesPerLine() // 4
        out32 = np.frombuffer(memoryview(out.bits()).cast("B"),
                              dtype=np.uint32).reshape(dh, obpl)

        h0, h1, h2, h3, h4, h5, h6, h7, h8 = h
        X = np.arange(dw, dtype=np.float32) + np.float32(0.5)
        band = max(1, 262144 // dw)             # bellek/önbellek dostu şerit işleme
        smax_x, smax_y = sw - 1, sh - 1

        for y0 in range(0, dh, band):
            y1 = min(dh, y0 + band)
            Y = (np.arange(y0, y1, dtype=np.float32) + np.float32(0.5))[:, None]
            w = h6 * X + (h7 * Y + h8)
            sx = (h0 * X + (h1 * Y + h2))
            sy = (h3 * X + (h4 * Y + h5))
            w_ok = (w * sgn) > 1e-9
            np.divide(sx, w, out=sx, where=w_ok)
            np.divide(sy, w, out=sy, where=w_ok)
            valid = w_ok & (sx >= 0.0) & (sx <= sw) & (sy >= 0.0) & (sy <= sh)
            if not valid.any():
                continue
            fx = np.clip(sx - 0.5, 0.0, smax_x)
            fy = np.clip(sy - 0.5, 0.0, smax_y)

            if aa:
                x0 = fx.astype(np.int32)
                y0i = fy.astype(np.int32)
                x1 = np.minimum(x0 + 1, smax_x)
                y1i = np.minimum(y0i + 1, smax_y)
                tx = ((fx - x0) * 256.0).astype(np.int32)[:, :, None]
                ty = ((fy - y0i) * 256.0).astype(np.int32)[:, :, None]
                rows = y1 - y0
                n = rows * dw

                def px4(yi, xi):
                    return src32[yi, xi].view(np.uint8).reshape(rows, dw, 4).astype(np.int32)
                itx, ity = 256 - tx, 256 - ty
                acc = px4(y0i, x0) * (itx * ity)
                acc += px4(y0i, x1) * (tx * ity)
                acc += px4(y1i, x0) * (itx * ty)
                acc += px4(y1i, x1) * (tx * ty)
                acc += 32768
                acc >>= 16
                res = acc.astype(np.uint8).view(np.uint32).reshape(rows, dw)
            else:
                xi = (fx + 0.5).astype(np.int32)
                yi = (fy + 0.5).astype(np.int32)
                res = src32[yi, xi]
            out32[y0:y1, :dw] = np.where(valid, res, np.uint32(0))
        return out, QPoint(min_x, min_y)

    # NumPy yoksa saf Python (yavaş) yedek
    sb = memoryview(src.bits()).cast("B").cast("I")
    ob = memoryview(out.bits()).cast("B").cast("I")
    sbpl = src.bytesPerLine() // 4
    obpl = out.bytesPerLine() // 4
    for dy in range(dh):
        py = dy + 0.5
        for dx in range(dw):
            px = dx + 0.5
            w = h[6] * px + h[7] * py + h[8]
            if w * sgn <= 0 or abs(w) < 1e-12:
                continue
            sx = (h[0] * px + h[1] * py + h[2]) / w
            sy = (h[3] * px + h[4] * py + h[5]) / w
            if 0.0 <= sx <= sw and 0.0 <= sy <= sh:
                xi = max(0, min(sw - 1, int(sx)))
                yi = max(0, min(sh - 1, int(sy)))
                ob[dy * obpl + dx] = sb[yi * sbpl + xi]
    return out, QPoint(min_x, min_y)


def image_is_opaque(img):
    """Görüntüde hiç şeffaf piksel yoksa True. NumPy yoksa eski davranış için True döner."""
    if np is None:
        return True
    im = img.convertToFormat(FMT)
    w, h = im.width(), im.height()
    if w <= 0 or h <= 0:
        return True
    arr = np.frombuffer(memoryview(im.bits()).cast("B"),
                        dtype=np.uint8).reshape(h, im.bytesPerLine() // 4, 4)[:, :w, 3]
    return bool(arr.min() == 255)


def line_icon(thickness):
    pm = QPixmap(56, 16)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.fillRect(2, (16 - min(thickness, 14)) // 2, 52, min(thickness, 14),
               _fg())
    p.end()
    return QIcon(pm)


def make_brush_texture(kind, color, size, aa=False):
    """Şekillerin iç dolgu ve dış çizgisinde kullanılmak üzere aktif fırça dokusu üretir."""
    tile = max(24, int(size * 4 + 24))
    pm = QPixmap(tile, tile)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, aa)
    rng = random.Random(42 + int(size))

    if kind in ("airbrush", "crayon", "natpencil"):
        density = {"airbrush": 0.35, "crayon": 0.65, "natpencil": 0.45}[kind]
        dots = int(tile * tile * density)
        for _ in range(dots):
            col = QColor(color)
            if kind != "airbrush":
                col.setAlphaF(rng.uniform(0.35, 1.0) * color.alphaF())
            else:
                col.setAlphaF(rng.uniform(0.25, 0.85) * color.alphaF())
            p.setPen(QPen(col, 1.4 if kind == "crayon" else 1.0))
            p.drawPoint(rng.randint(0, tile - 1), rng.randint(0, tile - 1))
    elif kind in ("calli1", "calli2"):
        col = QColor(color)
        p.setPen(QPen(col, max(1.5, size * 0.4)))
        step = max(4, int(size + 3))
        for i in range(-tile, tile * 2, step):
            if kind == "calli1":
                p.drawLine(i, tile, i + tile, 0)
            else:
                p.drawLine(i, 0, i + tile, tile)
    elif kind == "watercolor":
        col = QColor(color)
        col.setAlphaF(0.45 * color.alphaF())
        p.fillRect(0, 0, tile, tile, col)
        for _ in range(18):
            c2 = QColor(color)
            c2.setAlphaF(rng.uniform(0.08, 0.25) * color.alphaF())
            p.setBrush(c2)
            p.setPen(Qt.PenStyle.NoPen)
            r = rng.randint(4, max(6, tile // 2))
            p.drawEllipse(QPointF(rng.randint(0, tile), rng.randint(0, tile)), r, r)
    elif kind == "oil":
        col = QColor(color)
        col.setAlphaF(0.85 * color.alphaF())
        p.fillRect(0, 0, tile, tile, col)
        for y in range(0, tile, 3):
            c2 = QColor(color)
            c2.setAlphaF(rng.uniform(0.5, 1.0) * color.alphaF())
            p.setPen(QPen(c2, 2))
            p.drawLine(0, y, tile, y)
    elif kind == "marker":
        col = QColor(color)
        col.setAlphaF(0.6 * color.alphaF())
        p.fillRect(0, 0, tile, tile, col)
    else:
        p.fillRect(0, 0, tile, tile, color)

    p.end()
    return pm


# --------------------------------------------------------------------------
# 2. Veri modeli
# --------------------------------------------------------------------------
class Layer:
    def __init__(self, w, h, name="Layer", fill=None):
        self.image = QImage(max(1, w), max(1, h), FMT)
        self.image.fill(fill if fill is not None else TRANSPARENT)
        self.name = name
        self.visible = True
        self.opacity = 1.0

    def clone(self):
        c = Layer(1, 1, self.name)
        c.image = self.image.copy()
        c.visible = self.visible
        c.opacity = self.opacity
        return c


class Document:
    def __init__(self, w=614, h=460, image=None):
        if image is None:
            self.layers = [Layer(w, h, "Background", QColor("white"))]
        else:
            lay = Layer(1, 1, "Background")
            lay.image = image.convertToFormat(FMT)
            self.layers = [lay]
        self.current = 0
        self.undo_stack = []
        self.redo_stack = []
        self.path = None
        self.dirty = False

    @property
    def width(self):
        return self.layers[0].image.width()

    @property
    def height(self):
        return self.layers[0].image.height()

    @property
    def title(self):
        return os.path.basename(self.path) if self.path else "Untitled"

    def snapshot(self):
        return [l.clone() for l in self.layers], self.current

    def push_undo(self):
        self.undo_stack.append(self.snapshot())
        if len(self.undo_stack) > UNDO_LIMIT:
            self.undo_stack.pop(0)
        self.redo_stack.clear()
        self.dirty = True

    def _restore(self, snap):
        self.layers, self.current = snap
        self.current = max(0, min(self.current, len(self.layers) - 1))

    def undo(self):
        if not self.undo_stack:
            return False
        self.redo_stack.append(self.snapshot())
        self._restore(self.undo_stack.pop())
        self.dirty = True
        return True

    def redo(self):
        if not self.redo_stack:
            return False
        self.undo_stack.append(self.snapshot())
        self._restore(self.redo_stack.pop())
        self.dirty = True
        return True

    def render(self, overlay=None):
        img = QImage(self.width, self.height, FMT)
        img.fill(TRANSPARENT)
        p = QPainter(img)
        for i, l in enumerate(self.layers):
            if not l.visible:
                continue
            p.setOpacity(l.opacity)
            p.drawImage(0, 0, l.image)
            if overlay is not None and overlay[0] == i:
                p.setOpacity(l.opacity * overlay[2])
                p.drawImage(0, 0, overlay[1])
        p.end()
        return img


# --------------------------------------------------------------------------
# 3. Algoritmalar (Klasik + U²-Netp / MODNet ONNX)
# --------------------------------------------------------------------------
def flood_fill(img, x, y, color):
    w, h = img.width(), img.height()
    if not (0 <= x < w and 0 <= y < h):
        return
    a = color.alpha()
    target = ((a << 24) | ((color.red() * a // 255) << 16) |
              ((color.green() * a // 255) << 8) | (color.blue() * a // 255))
    mv = memoryview(img.bits()).cast("B").cast("I")
    old = mv[y * w + x]
    if old == target:
        return
    stack = [(x, y)]
    while stack:
        sx, sy = stack.pop()
        row = sy * w
        if mv[row + sx] != old:
            continue
        lx = sx
        while lx > 0 and mv[row + lx - 1] == old:
            lx -= 1
        rx = sx
        while rx < w - 1 and mv[row + rx + 1] == old:
            rx += 1
        mv[row + lx:row + rx + 1] = array("I", [target]) * (rx - lx + 1)
        for ny in (sy - 1, sy + 1):
            if 0 <= ny < h:
                nrow = ny * w
                inrun = False
                for i in range(lx, rx + 1):
                    if mv[nrow + i] == old:
                        if not inrun:
                            stack.append((i, ny))
                            inrun = True
                    else:
                        inrun = False


def advanced_edge_object_detect(img, seed_x, seed_y):
    w, h = img.width(), img.height()
    if not (0 <= seed_x < w and 0 <= seed_y < h):
        return None

    bits = memoryview(img.bits()).cast("B").cast("I")
    seed_val = bits[seed_y * (img.bytesPerLine() // 4) + seed_x]

    sr = (seed_val >> 16) & 0xFF
    sg = (seed_val >> 8) & 0xFF
    sb = seed_val & 0xFF

    mask = QImage(w, h, QImage.Format.Format_Grayscale8)
    mask.fill(0)
    mbpl = mask.bytesPerLine()
    mbits = memoryview(mask.bits()).cast("B")
    sbpl = img.bytesPerLine() // 4

    visited = bytearray(w * h)
    queue = deque([(seed_x, seed_y)])
    visited[seed_y * w + seed_x] = 1

    min_x, max_x = seed_x, seed_x
    min_y, max_y = seed_y, seed_y

    tolerance = 45

    while queue:
        cx, cy = queue.popleft()
        idx = cy * w + cx
        mbits[cy * mbpl + cx] = 255

        if cx < min_x: min_x = cx
        if cx > max_x: max_x = cx
        if cy < min_y: min_y = cy
        if cy > max_y: max_y = cy

        for nx, ny in ((cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx, cy - 1)):
            if 0 <= nx < w and 0 <= ny < h:
                n_idx = ny * w + nx
                if not visited[n_idx]:
                    val = bits[ny * sbpl + nx]
                    nr = (val >> 16) & 0xFF
                    ng = (val >> 8) & 0xFF
                    nb = val & 0xFF

                    dist = math.sqrt((sr - nr) ** 2 + (sg - ng) ** 2 + (sb - nb) ** 2)
                    if dist < tolerance:
                        visited[n_idx] = 1
                        queue.append((nx, ny))

    rect = QRect(min_x, min_y, max_x - min_x + 1, max_y - min_y + 1)
    return rect, mask


def _gray_to_np(img):
    """Grayscale8 QImage -> (h, w) uint8 dizisi (satır dolgusu/stride güvenli)."""
    g = img.convertToFormat(QImage.Format.Format_Grayscale8)
    w, h = g.width(), g.height()
    bpl = g.bytesPerLine()
    raw = np.frombuffer(memoryview(g.bits()).cast("B"), dtype=np.uint8)
    return raw[:bpl * h].reshape(h, bpl)[:, :w].copy()


def _np_to_gray(arr):
    """(h, w) uint8 dizisi -> 32-bit hizalı Grayscale8 QImage."""
    arr = np.asarray(arr, dtype=np.uint8)
    h, w = arr.shape
    bpl = (w + 3) // 4 * 4
    buf = np.zeros((h, bpl), dtype=np.uint8)
    buf[:, :w] = arr
    return QImage(buf.data, w, h, bpl, QImage.Format.Format_Grayscale8).copy()


def _argb_to_np(img):
    """FMT QImage -> (h, w, 4) uint8 (bellek sırası B,G,R,A; premultiplied)."""
    im = img.convertToFormat(FMT)
    w, h = im.width(), im.height()
    bpl = im.bytesPerLine()
    raw = np.frombuffer(memoryview(im.bits()).cast("B"), dtype=np.uint8)
    return raw[:bpl * h].reshape(h, bpl // 4, 4)[:, :w, :].copy()


def _np_to_argb(arr):
    arr = np.ascontiguousarray(arr, dtype=np.uint8)
    h, w = arr.shape[:2]
    return QImage(arr.data, w, h, w * 4, FMT).copy()


def _box_blur_np(a, r):
    """Ayrılabilir kutu bulanıklığı (kümülatif toplam; O(w*h))."""
    a = a.astype(np.float64)
    k = 2 * r + 1
    for axis in (1, 0):
        pad_w = [(0, 0), (0, 0)]
        pad_w[axis] = (r, r)
        p = np.pad(a, pad_w, mode="edge")
        cs = np.cumsum(p, axis=axis)
        zero_shape = list(cs.shape)
        zero_shape[axis] = 1
        cs = np.concatenate([np.zeros(zero_shape), cs], axis=axis)
        if axis == 1:
            a = (cs[:, k:] - cs[:, :-k]) / k
        else:
            a = (cs[k:, :] - cs[:-k, :]) / k
    return a.astype(np.float32)


def _dilate_np(a, r):
    h, w = a.shape
    p = np.pad(a, ((0, 0), (r, r)), mode="constant")
    out = p[:, 0:w].copy()
    for i in range(1, 2 * r + 1):
        out = np.maximum(out, p[:, i:i + w])
    p = np.pad(out, ((r, r), (0, 0)), mode="constant")
    res = p[0:h, :].copy()
    for i in range(1, 2 * r + 1):
        res = np.maximum(res, p[i:i + h, :])
    return res


def _dilate_grayscale(gray_img, radius=4):
    """Çizgi kopmalarını birleştirmek için maksimum filtre (dilation) uygular."""
    w, h = gray_img.width(), gray_img.height()
    if w <= 0 or h <= 0 or radius <= 0:
        return gray_img.copy()
    if np is not None:
        return _np_to_gray(_dilate_np(_gray_to_np(gray_img), int(radius)))
    # NumPy yoksa saf Python (yavaş) - satır dolgusuna (bytesPerLine) saygılı
    g = gray_img.convertToFormat(QImage.Format.Format_Grayscale8)
    bpl = g.bytesPerLine()
    src = bytes(memoryview(g.bits()).cast("B"))
    horiz = bytearray(bpl * h)
    out_img = QImage(w, h, QImage.Format.Format_Grayscale8)
    obpl = out_img.bytesPerLine()
    dst = memoryview(out_img.bits()).cast("B")
    for y in range(h):
        row = y * bpl
        for x in range(w):
            x0, x1 = max(0, x - radius), min(w, x + radius + 1)
            horiz[row + x] = max(src[row + x0:row + x1])
    for y in range(h):
        y0, y1 = max(0, y - radius), min(h, y + radius + 1)
        for x in range(w):
            m = 0
            for yy in range(y0, y1):
                v = horiz[yy * bpl + x]
                if v > m:
                    m = v
            dst[y * obpl + x] = m
    return out_img


def estimate_pseudo_depth_map(img, merge_radius=5):
    """Klasik yoğunluk/kenar haritası (açık = yoğun/ön plan, koyu = düz/arka plan)."""
    src = img.convertToFormat(FMT)
    w, h = src.width(), src.height()
    if w <= 0 or h <= 0:
        return QImage(max(1, w), max(1, h), QImage.Format.Format_Grayscale8)

    scale = min(1.0, 960.0 / max(w, h))
    pw, ph = max(1, int(round(w * scale))), max(1, int(round(h * scale)))
    work = src.scaled(pw, ph, Qt.AspectRatioMode.IgnoreAspectRatio,
                      Qt.TransformationMode.SmoothTransformation) if scale < 1.0 else src

    if np is not None:
        a = _argb_to_np(work).astype(np.float32)
        luma = 0.299 * a[:, :, 2] + 0.587 * a[:, :, 1] + 0.114 * a[:, :, 0]
        p = np.pad(luma, 1, mode="edge")
        gx = np.abs(p[1:-1, 2:] - p[1:-1, :-2])
        gy = np.abs(p[2:, 1:-1] - p[:-2, 1:-1])
        edge = gx + gy
        d = np.where(edge < 14, 0, np.minimum(255, edge * 1.35)).astype(np.uint8)
        p_img = _np_to_gray(d)
    else:
        sb = memoryview(work.bits()).cast("B").cast("I")
        wbpl = work.bytesPerLine() // 4
        p_img = QImage(pw, ph, QImage.Format.Format_Grayscale8)
        pbpl = p_img.bytesPerLine()
        db = memoryview(p_img.bits()).cast("B")
        luma = [0] * (pw * ph)
        for y in range(ph):
            for x in range(pw):
                v = sb[y * wbpl + x]
                luma[y * pw + x] = int(0.299 * ((v >> 16) & 0xFF) +
                                       0.587 * ((v >> 8) & 0xFF) +
                                       0.114 * (v & 0xFF))
        for y in range(ph):
            row = y * pw
            ym = max(0, y - 1) * pw
            yp = min(ph - 1, y + 1) * pw
            for x in range(pw):
                xm, xp = max(0, x - 1), min(pw - 1, x + 1)
                edge = abs(luma[row + xp] - luma[row + xm]) + abs(luma[yp + x] - luma[ym + x])
                db[y * pbpl + x] = 0 if edge < 14 else min(255, int(edge * 1.35))

    merged = _dilate_grayscale(p_img, radius=max(1, int(round(merge_radius * scale))))
    if (merged.width(), merged.height()) != (w, h):
        merged = merged.scaled(w, h, Qt.AspectRatioMode.IgnoreAspectRatio,
                               Qt.TransformationMode.SmoothTransformation)
    return merged


class OnnxBgSegmenter:
    """
    CPU ağırlıklı sistemler için hafif ONNX ön plan/alfa maske çıkarıcı
    (U²-Netp / MODNet uyumlu; varsayılan olarak ./model.onnx kullanır).
    """
    def __init__(self, default_path=DEFAULT_ONNX_MODEL):
        self.session = None
        self.model_path = None
        self.norm_mode = "imagenet"
        self.default_path = default_path

    def try_autoload(self, path=DEFAULT_ONNX_MODEL):
        if not HAVE_ORT or not path:
            return False
        candidates = [path, "./model.onnx"]
        for p in candidates:
            if p and os.path.isfile(p):
                try:
                    self.load_model(p, self.norm_mode)
                    return True
                except Exception:
                    pass
        return False

    def load_model(self, path, norm_mode="imagenet"):
        if not HAVE_ORT:
            raise RuntimeError(_("onnxruntime and numpy are not installed."))
        opts = ort.SessionOptions()
        opts.intra_op_num_threads = max(1, min(4, (os.cpu_count() or 2) // 2 or 1))
        opts.graph_optimization_level = ort.GraphOptimizationLevel.ORT_ENABLE_ALL
        self.session = ort.InferenceSession(
            path, sess_options=opts, providers=["CPUExecutionProvider"]
        )
        self.model_path = path
        self.norm_mode = norm_mode

    def is_loaded(self):
        return self.session is not None

    def _preprocess(self, qimg, target_w, target_h):
        scaled = qimg.convertToFormat(FMT).scaled(
            target_w, target_h,
            Qt.AspectRatioMode.IgnoreAspectRatio,
            Qt.TransformationMode.SmoothTransformation,
        )
        mv = memoryview(scaled.bits()).cast("B").cast("I")
        arr = np.frombuffer(mv, dtype=np.uint32).reshape(target_h, target_w)
        r = ((arr >> 16) & 0xFF).astype(np.float32) / 255.0
        g = ((arr >> 8) & 0xFF).astype(np.float32) / 255.0
        b = (arr & 0xFF).astype(np.float32) / 255.0

        if self.norm_mode == "imagenet":
            r = (r - 0.485) / 0.229
            g = (g - 0.456) / 0.224
            b = (b - 0.406) / 0.225
        elif self.norm_mode == "neg1_1":
            r = (r - 0.5) / 0.5
            g = (g - 0.5) / 0.5
            b = (b - 0.5) / 0.5

        return np.stack([r, g, b], axis=0)[np.newaxis, ...].astype(np.float32)

    def predict_alpha_mask(self, qimg, fallback_size=320, invert=False):
        if self.session is None:
            raise RuntimeError(_("The ONNX model is not loaded."))
        if not HAVE_ORT:
            raise RuntimeError(_("onnxruntime and numpy are not installed."))

        inp = self.session.get_inputs()[0]
        h_in, w_in = fallback_size, fallback_size
        if len(inp.shape) == 4:
            if isinstance(inp.shape[2], int) and inp.shape[2] > 0:
                h_in = inp.shape[2]
            if isinstance(inp.shape[3], int) and inp.shape[3] > 0:
                w_in = inp.shape[3]

        tensor = self._preprocess(qimg, w_in, h_in)
        if len(inp.shape) == 4 and inp.shape[-1] == 3:
            tensor = np.transpose(tensor, (0, 2, 3, 1))

        outputs = self.session.run(None, {inp.name: tensor})
        raw = outputs[0]
        if isinstance(raw, (list, tuple)):
            raw = raw[0]
        m = np.squeeze(np.asarray(raw, dtype=np.float32))
        if m.ndim > 2:
            m = m[0]

        m_min, m_max = float(m.min()), float(m.max())
        if m_max > m_min:
            m = (m - m_min) / (m_max - m_min)
        else:
            m = np.zeros_like(m, dtype=np.float32)

        if invert:
            m = 1.0 - m

        u8 = np.clip(m * 255.0, 0, 255).astype(np.uint8)
        small_mask = QImage(u8.data, u8.shape[1], u8.shape[0], u8.shape[1],
                            QImage.Format.Format_Grayscale8).copy()
        if (small_mask.width(), small_mask.height()) != (qimg.width(), qimg.height()):
            small_mask = small_mask.scaled(
                qimg.width(), qimg.height(),
                Qt.AspectRatioMode.IgnoreAspectRatio,
                Qt.TransformationMode.SmoothTransformation,
            )
        return small_mask


def apply_mask_to_image(img, mask_gray, threshold=90, feather=12):
    """0..255 gri maskeyi (255 = koru, 0 = şeffaf yap) kullanarak görseli ayıklar.
    Düzeltmeler: Grayscale8 satır dolgusu (stride) hatası giderildi; bulanıklık
    saf Python yerine NumPy kümülatif toplamla yapılır (yüzlerce kat hızlı)."""
    src = img.convertToFormat(FMT)
    w, h = src.width(), src.height()
    if w <= 0 or h <= 0:
        return src

    m = mask_gray.convertToFormat(QImage.Format.Format_Grayscale8)
    if (m.width(), m.height()) != (w, h):
        m = m.scaled(w, h, Qt.AspectRatioMode.IgnoreAspectRatio,
                     Qt.TransformationMode.SmoothTransformation)

    half = max(0, feather // 2)
    low = max(0, min(254, threshold - half))
    high = min(255, max(low + 1, threshold + half))
    span = float(max(1, high - low))

    if np is not None:
        ma = _gray_to_np(m).astype(np.float32)
        if feather > 1:
            ma = _box_blur_np(ma, max(1, min(10, feather // 3)))
        ratio = np.clip((ma - low) / span, 0.0, 1.0)
        ratio = np.where(ma <= low, 0.0, np.where(ma >= high, 1.0, ratio))
        px = _argb_to_np(src).astype(np.float32)
        out = np.rint(px * ratio[:, :, None]).astype(np.uint8)   # premultiplied: tüm kanallar
        return _np_to_argb(out)

    # NumPy yok: eşik tabanlı, stride-güvenli saf Python
    out = src.copy()
    ob = memoryview(out.bits()).cast("B").cast("I")
    obpl = out.bytesPerLine() // 4
    mb = memoryview(m.bits()).cast("B")
    mbpl = m.bytesPerLine()
    for y in range(h):
        for x in range(w):
            v = mb[y * mbpl + x]
            i = y * obpl + x
            if v <= low:
                ob[i] = 0
            elif v < high:
                px = ob[i]
                ratio = (v - low) / span
                ob[i] = ((int(round(((px >> 24) & 0xFF) * ratio)) << 24) |
                         (int(round(((px >> 16) & 0xFF) * ratio)) << 16) |
                         (int(round(((px >> 8) & 0xFF) * ratio)) << 8) |
                         int(round((px & 0xFF) * ratio)))
    return out


class _RemoveBgWorker(QThread):
    progress = Signal(int, str)
    finished_bg = Signal(object, object)  # (used_mask_or_none, result_qimg)
    failed_bg = Signal(str)

    def __init__(self, qimg, segmenter, use_ai, size_px, invert,
                 existing_mask, threshold, feather, parent=None):
        super().__init__(parent)
        self.qimg = qimg
        self.segmenter = segmenter
        self.use_ai = use_ai
        self.size_px = size_px
        self.invert = invert
        self.existing_mask = existing_mask
        self.threshold = threshold
        self.feather = feather

    def run(self):
        try:
            mask = self.existing_mask
            used_mask = None

            if mask is None or mask.isNull():
                if self.use_ai and self.segmenter is not None and self.segmenter.is_loaded():
                    self.progress.emit(20, "Generating AI mask...")
                    mask = self.segmenter.predict_alpha_mask(
                        self.qimg, fallback_size=self.size_px, invert=self.invert
                    )
                    used_mask = mask
                    self.progress.emit(65, "Applying mask...")
                else:
                    self.progress.emit(20, "Preparing classic map...")
                    mask = estimate_pseudo_depth_map(self.qimg)
                    used_mask = mask
                    self.progress.emit(65, "Applying mask...")
            else:
                self.progress.emit(55, "Applying existing mask...")

            result = apply_mask_to_image(
                self.qimg, mask, threshold=self.threshold, feather=self.feather
            )
            self.progress.emit(100, "Done")
            self.finished_bg.emit(used_mask, result)
        except Exception as exc:
            self.failed_bg.emit(str(exc))


def remove_background_with_depth(img, depth_map=None, threshold=90, feather=12):
    src = img.convertToFormat(FMT)
    if depth_map is None or depth_map.isNull():
        depth_map = estimate_pseudo_depth_map(src)
    return apply_mask_to_image(src, depth_map, threshold=threshold, feather=feather)


def advanced_remove_background(img, depth_map=None, threshold=90):
    return remove_background_with_depth(img, depth_map=depth_map, threshold=threshold)


def apply_depth_shift_once(img, depth_map, shift_x=0.5, shift_y=0.25, strength=0.0):
    src = img.convertToFormat(FMT)
    if not strength:
        return src.copy()
    w, h = src.width(), src.height()
    if w <= 0 or h <= 0:
        return QImage(max(1, w), max(1, h), FMT)

    d_gray = depth_map.convertToFormat(QImage.Format.Format_Grayscale8)
    if d_gray.width() != w or d_gray.height() != h:
        d_gray = d_gray.scaled(w, h, Qt.AspectRatioMode.IgnoreAspectRatio,
                               Qt.TransformationMode.SmoothTransformation)
    max_x, max_y = w - 1, h - 1

    if np is not None:
        d = _gray_to_np(d_gray).astype(np.float32) / 255.0
        factor = (d - 0.5) * 2.0 * float(strength)
        xs = np.arange(w, dtype=np.float32)[None, :]
        ys = np.arange(h, dtype=np.float32)[:, None]
        sx = np.rint(xs - shift_x * factor).astype(np.int32)
        sy = np.rint(ys - shift_y * factor).astype(np.int32)
        sx = np.where(sx < 0, np.minimum(max_x, -sx), sx)
        sx = np.where(sx > max_x, np.maximum(0, 2 * max_x - sx), sx)
        sy = np.where(sy < 0, np.minimum(max_y, -sy), sy)
        sy = np.where(sy > max_y, np.maximum(0, 2 * max_y - sy), sy)
        bpl = src.bytesPerLine() // 4
        arr32 = np.frombuffer(memoryview(src.bits()).cast("B"),
                              dtype=np.uint32)[:bpl * h].reshape(h, bpl)[:, :w]
        res = np.ascontiguousarray(arr32[sy, sx])
        return QImage(res.view(np.uint8).data, w, h, w * 4, FMT).copy()

    out = QImage(w, h, FMT)
    sb = memoryview(src.bits()).cast("B").cast("I")
    ob = memoryview(out.bits()).cast("B").cast("I")
    db = memoryview(d_gray.bits()).cast("B")
    sbpl, obpl, dbpl = src.bytesPerLine() // 4, out.bytesPerLine() // 4, d_gray.bytesPerLine()
    for y in range(h):
        for x in range(w):
            factor = (db[y * dbpl + x] / 255.0 - 0.5) * 2.0 * strength
            sx = int(round(x - shift_x * factor))
            sy = int(round(y - shift_y * factor))
            sx = min(max_x, -sx) if sx < 0 else (max(0, 2 * max_x - sx) if sx > max_x else sx)
            sy = min(max_y, -sy) if sy < 0 else (max(0, 2 * max_y - sy) if sy > max_y else sy)
            ob[y * obpl + x] = sb[sy * sbpl + sx]
    return out


def _diffuse_fill(filled, hole, iters):
    """Boşluğu (hole) çevresindeki bilinen piksellerden difüzyonla doldurur."""
    for _ in range(iters):
        p = np.pad(filled, ((1, 1), (1, 1), (0, 0)), mode="edge")
        avg = (p[:-2, 1:-1] + p[2:, 1:-1] + p[1:-1, :-2] + p[1:-1, 2:]) * 0.25
        filled[hole] = avg[hole]
    return filled


def _inpaint_np(crop, hole):
    """Piramitli difüzyon: büyük boşluklar için kaba -> ince çözüm."""
    h, w = hole.shape
    ys, xs = np.nonzero(hole)
    hh = ys.max() - ys.min() + 1
    hw = xs.max() - xs.min() + 1
    known = ~hole
    filled = crop.astype(np.float32).copy()
    if known.any():
        filled[hole] = filled[known].mean(axis=0)
    else:
        filled[hole] = 255.0
        return filled
    if max(hh, hw) <= 48:
        return _diffuse_fill(filled, hole, 120)
    # kaba seviyeye in
    f = 2
    while max(hh, hw) / f > 48 and f < 16:
        f *= 2
    ch, cw = (h + f - 1) // f, (w + f - 1) // f
    pad_h, pad_w = ch * f - h, cw * f - w
    cp = np.pad(filled, ((0, pad_h), (0, pad_w), (0, 0)), mode="edge")
    hp = np.pad(hole, ((0, pad_h), (0, pad_w)), mode="edge")
    kp = np.pad(known, ((0, pad_h), (0, pad_w)), mode="edge")
    small = cp.reshape(ch, f, cw, f, 4).mean(axis=(1, 3))
    # bilinen piksel ağırlıklı ortalama (delik pikselleri katkı vermesin)
    wk = kp.reshape(ch, f, cw, f).sum(axis=(1, 3)).astype(np.float32)
    ksum = (cp * kp[:, :, None]).reshape(ch, f, cw, f, 4).sum(axis=(1, 3))
    s_hole = wk == 0
    small = np.where(s_hole[:, :, None], small, ksum / np.maximum(wk, 1.0)[:, :, None])
    if s_hole.any():
        if (~s_hole).any():
            small[s_hole] = small[~s_hole].mean(axis=0)
        small = _diffuse_fill(small, s_hole, 200)
    up = np.repeat(np.repeat(small, f, axis=0), f, axis=1)[:h, :w]
    filled[hole] = up[hole]
    return _diffuse_fill(filled, hole, 40)


def advanced_inpainting(img, rect):
    """Seçili dikdörtgeni çevresindeki piksellerden (difüzyon) doldurur."""
    w, h = img.width(), img.height()
    x0, y0 = max(0, rect.x()), max(0, rect.y())
    x1, y1 = min(w, rect.x() + rect.width()), min(h, rect.y() + rect.height())
    src = img.convertToFormat(FMT)
    if x1 <= x0 or y1 <= y0:
        return src.copy()
    if np is None:
        out = src.copy()
        bits = memoryview(out.bits()).cast("B").cast("I")
        bpl = out.bytesPerLine() // 4
        acc = [0, 0, 0, 0]
        for xx in list(range(x0, x1)):
            for yy in (max(0, y0 - 1), min(h - 1, y1)):
                p = bits[yy * bpl + xx]
                for i, sh in enumerate((16, 8, 0)):
                    acc[i] += (p >> sh) & 0xFF
                acc[3] += 1
        n = max(1, acc[3])
        col = (255 << 24) | ((acc[0] // n) << 16) | ((acc[1] // n) << 8) | (acc[2] // n)
        for yy in range(y0, y1):
            for xx in range(x0, x1):
                bits[yy * bpl + xx] = col
        return out

    m = 40
    cx0, cy0 = max(0, x0 - m), max(0, y0 - m)
    cx1, cy1 = min(w, x1 + m), min(h, y1 + m)
    arr = _argb_to_np(src)
    crop = arr[cy0:cy1, cx0:cx1].astype(np.float32)
    hole = np.zeros(crop.shape[:2], dtype=bool)
    hole[y0 - cy0:y1 - cy0, x0 - cx0:x1 - cx0] = True
    filled = _inpaint_np(crop, hole)
    filled[hole, 3] = 255.0                      # doldurulan alan opak
    filled[hole, :3] = np.minimum(filled[hole, :3], 255.0)
    arr[cy0:cy1, cx0:cx1] = np.clip(np.rint(filled), 0, 255).astype(np.uint8)
    return _np_to_argb(arr)


def advanced_content_aware_expand(img, new_w, new_h):
    """Tuvali merkezden genişletir; yeni alanı kenar piksellerinin yansımasıyla (4 yön) doldurur."""
    src = img.convertToFormat(FMT)
    old_w, old_h = src.width(), src.height()
    new_w, new_h = max(old_w, int(new_w)), max(old_h, int(new_h))
    if (new_w, new_h) == (old_w, old_h):
        return src.copy()
    ox, oy = (new_w - old_w) // 2, (new_h - old_h) // 2
    if np is not None:
        arr = _argb_to_np(src)
        pads = ((oy, new_h - old_h - oy), (ox, new_w - old_w - ox), (0, 0))
        try:
            out = np.pad(arr, pads, mode="symmetric")
        except Exception:
            out = np.pad(arr, pads, mode="edge")
        return _np_to_argb(out)
    new_img = QImage(new_w, new_h, FMT)
    new_img.fill(QColor("white"))
    p = QPainter(new_img)
    p.drawImage(ox, oy, src)
    p.end()
    return new_img


def shape_path(kind, r):
    x, y, w, h = r.x(), r.y(), r.width(), r.height()

    def U(u, v):
        return QPointF(x + u * w, y + v * h)

    path = QPainterPath()

    def poly(pts, mapper=None):
        if mapper:
            pts = [mapper(u, v) for u, v in pts]
        path.addPolygon(QPolygonF([U(u, v) for u, v in pts]))
        path.closeSubpath()

    def star(n, inner):
        pts = []
        for i in range(n * 2):
            a = math.radians(-90 + 180.0 * i / n)
            rad = 0.5 if i % 2 == 0 else 0.5 * inner
            pts.append((0.5 + rad * math.cos(a), 0.5 + rad * math.sin(a)))
        poly(pts)

    def regular(n, start):
        poly([(0.5 + 0.5 * math.cos(math.radians(start + 360.0 * k / n)),
               0.5 + 0.5 * math.sin(math.radians(start + 360.0 * k / n)))
              for k in range(n)])

    if kind == "oval":
        path.addEllipse(r)
    elif kind == "rect":
        path.addRect(r)
    elif kind == "rounded":
        rad = min(w, h) * 0.25
        path.addRoundedRect(r, rad, rad)
    elif kind == "triangle":
        poly([(0.5, 0), (1, 1), (0, 1)])
    elif kind == "rtriangle":
        poly([(0, 0), (0, 1), (1, 1)])
    elif kind == "diamond":
        poly([(0.5, 0), (1, 0.5), (0.5, 1), (0, 0.5)])
    elif kind == "pentagon":
        regular(5, -90)
    elif kind == "hexagon":
        regular(6, 0)
    elif kind.startswith("arrow_"):
        base = [(0, .3), (.6, .3), (.6, 0), (1, .5), (.6, 1), (.6, .7), (0, .7)]
        mp = {"r": lambda u, v: (u, v), "l": lambda u, v: (1 - u, v),
              "u": lambda u, v: (v, 1 - u), "d": lambda u, v: (1 - v, u)}[kind[-1]]
        poly(base, mp)
    elif kind == "star4":
        star(4, 0.4)
    elif kind == "star5":
        star(5, 0.382)
    elif kind == "star6":
        star(6, 0.5)
    elif kind == "heart":
        path.moveTo(U(.5, 1))
        path.cubicTo(U(.05, .65), U(0, .3), U(.2, .1))
        path.cubicTo(U(.35, -.03), U(.5, .1), U(.5, .25))
        path.cubicTo(U(.5, .1), U(.65, -.03), U(.8, .1))
        path.cubicTo(U(1, .3), U(.95, .65), U(.5, 1))
        path.closeSubpath()
    elif kind == "lightning":
        poly([(.55, 0), (.15, .55), (.45, .55), (.3, 1), (.85, .4),
              (.55, .4), (.75, 0)])
    elif kind in ("callout_round", "callout_oval"):
        body = QRectF(x, y, w, h * .75)
        if kind == "callout_round":
            rad = min(w, h) * .15
            path.addRoundedRect(body, rad, rad)
        else:
            path.addEllipse(body)
        tail = QPainterPath()
        tail.addPolygon(QPolygonF([U(.22, .66), U(.12, 1), U(.42, .7)]))
        tail.closeSubpath()
        path = path.united(tail)
    elif kind == "callout_cloud":
        for (a, b, c, d) in ((.05, .3, .4, .45), (.3, .05, .4, .5),
                             (.55, .3, .4, .45), (.2, .4, .6, .4)):
            e = QPainterPath()
            e.addEllipse(QRectF(x + a * w, y + b * h * .85, c * w, d * h * .85))
            path = path.united(e)
        for (a, b, c) in ((.15, .85, .08), (.05, .97, .04)):
            e = QPainterPath()
            e.addEllipse(QRectF(x + (a - c) * w, y + (b - c) * h,
                                2 * c * w, 2 * c * h))
            path = path.united(e)
    else:
        path.addRect(r)
    return path


class Selection:
    def __init__(self, rect, path=None):
        self.rect = QRect(rect)
        self.path = path
        self.image = None
        self.layer = 0


class _TextDragGrip(QLabel):
    """Yazı önizlemesini sürükleyerek taşımak için küçük tutamaç."""

    def __init__(self, canvas, parent=None):
        super().__init__("⠿", parent)
        self.canvas = canvas
        self._press_global = None
        self._orig_pos = None
        self.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.setCursor(Qt.CursorShape.SizeAllCursor)
        self.setFixedHeight(16)
        self.setToolTip(_("Drag to move the text"))
        self.setStyleSheet(
            "QLabel { background: palette(highlight); color: palette(highlightedText);"
            " border-radius: 3px; font-size: 11px; padding: 0 4px; }"
        )

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self.canvas.text_state is not None:
            self._press_global = e.globalPosition().toPoint()
            self._orig_pos = QPoint(self.canvas.text_state["pos"])
            e.accept()
            return
        super().mousePressEvent(e)

    def mouseMoveEvent(self, e):
        if self._press_global is not None and self.canvas.text_state is not None:
            delta = e.globalPosition().toPoint() - self._press_global
            z = max(0.01, self.canvas.zoom)
            nx = int(round(self._orig_pos.x() + delta.x() / z))
            ny = int(round(self._orig_pos.y() + delta.y() / z))
            self.canvas.text_state["pos"] = QPoint(nx, ny)
            self.canvas._text_resize()
            e.accept()
            return
        super().mouseMoveEvent(e)

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self._press_global is not None:
            self._press_global = None
            self._orig_pos = None
            e.accept()
            return
        super().mouseReleaseEvent(e)


# --------------------------------------------------------------------------
# 4. Tuval
# --------------------------------------------------------------------------
class Canvas(QWidget):
    zoomChanged = Signal(float)
    sizeChanged = Signal()
    cursorMoved = Signal(int, int)
    selectionChanged = Signal(object)
    colorPicked = Signal(object, bool)
    toolRequested = Signal(str)
    edited = Signal()
    aaChanged = Signal(bool)

    def __init__(self, doc, scroll, parent=None):
        super().__init__(parent)
        self.doc = doc
        self.scroll = scroll
        self.zoom = 1.0
        self.tool = "pencil"
        self.color1 = QColor("black")
        self.color2 = QColor("white")
        self.size = 3
        self.opacity = 1.0
        self.anti_aliasing = False
        self.brush_kind = "brush"
        self.shape_kind = "rect"
        self.shape_outline_mode = "solid"
        self.shape_fill_mode = "none"
        self.shape_outline_brush = "brush"
        self.shape_fill_brush = "brush"
        self.outline = True
        self.fill = True
        self.show_grid = False
        self.sel = None
        self.drag = None
        self.shape = None
        self.overlay = None
        self.stroke_buf = None
        self.rubber = None
        self.text_edit = None
        self.text_grip = None
        self.text_state = None
        self._clip_store = None
        self.warp_enabled = False
        self.warp_quad = None
        self._warp_timer = QTimer(self)
        self._warp_timer.setSingleShot(True)
        self._warp_timer.setInterval(8)
        self._warp_timer.timeout.connect(self._warp_flush)
        self.tf = dict(family="Sans Serif", size=24, bold=False, italic=False,
                       underline=False, strike=False, opaque=False)

        self.depth_map = None
        self.depth_strength = 0.0
        self.depth_bg_threshold = 90
        self.depth_feather = 12
        self.ai_segmenter = OnnxBgSegmenter(DEFAULT_ONNX_MODEL)

        self._comp = None
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        self.checker = self._make_checker()
        self.tool_cursor = Qt.CursorShape.CrossCursor
        self.air_timer = QTimer(self)
        self.air_timer.setInterval(30)
        self.air_timer.timeout.connect(self._air_tick)
        self.update_size()

    def set_anti_aliasing(self, enabled):
        val = bool(enabled)
        if self.anti_aliasing == val:
            return
        self.anti_aliasing = val
        if self.text_edit is not None:
            self.text_edit.setFont(self._font(self.zoom, aa=self.anti_aliasing))
            self._text_resize()
        self.aaChanged.emit(val)
        self.update()

    def _xform_mode(self, aa=None):
        use_aa = self.anti_aliasing if aa is None else bool(aa)
        return (Qt.TransformationMode.SmoothTransformation if use_aa
                else Qt.TransformationMode.FastTransformation)

    def set_depth_map(self, qimg):
        self.depth_map = (qimg.convertToFormat(QImage.Format.Format_Grayscale8)
                          if qimg and not qimg.isNull() else None)
        self.invalidate()

    def apply_depth_shift_to_layer(self, strength=None):
        if self.depth_map is None:
            return
        if strength is not None:
            self.depth_strength = float(strength)
        if not self.depth_strength:
            return
        self.begin_edit()
        layer = self.cur_layer()
        layer.image = apply_depth_shift_once(layer.image, self.depth_map,
                                             0.5, 0.25, self.depth_strength)
        self.invalidate()

    @staticmethod
    def _make_checker():
        pm = QPixmap(16, 16)
        pm.fill(QColor("#ffffff"))
        p = QPainter(pm)
        p.fillRect(0, 0, 8, 8, QColor("#d9d9d9"))
        p.fillRect(8, 8, 8, 8, QColor("#d9d9d9"))
        p.end()
        return pm

    @staticmethod
    def pc(pt):
        return QPointF(math.floor(pt.x()) + .5, math.floor(pt.y()) + .5)

    def to_img(self, pos):
        return QPointF((pos.x() - MARGIN) / self.zoom,
                       (pos.y() - MARGIN) / self.zoom)

    def img_rect(self):
        return QRect(0, 0, self.doc.width, self.doc.height)

    def cur_layer(self):
        return self.doc.layers[self.doc.current]

    def update_size(self):
        self.setFixedSize(int(round(self.doc.width * self.zoom)) + MARGIN + PAD,
                          int(round(self.doc.height * self.zoom)) + MARGIN + PAD)

    def invalidate(self):
        self._comp = None
        self.update()

    def composite(self):
        if self._comp is None:
            self._comp = self.doc.render(self.overlay)
        return self._comp

    def begin_edit(self):
        self.doc.push_undo()
        self.edited.emit()

    def _after_history(self):
        self.update_size()
        self.invalidate()
        self.sizeChanged.emit()
        self.selectionChanged.emit(None)
        self.edited.emit()

    def undo(self):
        self.finish_pending()
        self.commit_text()
        self.commit_selection()
        if self.doc.undo():
            self._after_history()

    def redo(self):
        self.finish_pending()
        self.commit_text()
        self.commit_selection()
        if self.doc.redo():
            self._after_history()

    def handle_rects(self):
        w = int(round(self.doc.width * self.zoom))
        h = int(round(self.doc.height * self.zoom))
        s = HANDLE
        lo = MARGIN - 2 - s
        right = MARGIN + w + 2
        bottom = MARGIN + h + 2
        cx = MARGIN + w // 2 - s // 2
        cy = MARGIN + h // 2 - s // 2
        return {"tl": QRect(lo, lo, s, s), "t": QRect(cx, lo, s, s),
                "tr": QRect(right, lo, s, s), "l": QRect(lo, cy, s, s),
                "r": QRect(right, cy, s, s), "bl": QRect(lo, bottom, s, s),
                "b": QRect(cx, bottom, s, s), "br": QRect(right, bottom, s, s)}

    def _clamp_w(self, pt):
        """Widget koordinatındaki noktayı görünür alanın içine sıkıştırır."""
        return QPointF(max(5.0, min(self.width() - 5.0, pt.x())),
                       max(5.0, min(self.height() - 5.0, pt.y())))

    def set_document(self, doc):
        self.cancel_pending()
        self.sel = None
        self.depth_map = None          # eski belgenin maskesi yenisine uygulanmasın
        self.warp_quad = None
        self.doc = doc
        self.update_size()
        self.invalidate()
        self.sizeChanged.emit()
        self.selectionChanged.emit(None)
        self.edited.emit()
        
    # ------------------------------------------------------------------
    # Perspective Warp
    # ------------------------------------------------------------------
    def set_warp_enabled(self, enabled):
        val = bool(enabled)
        if self.warp_enabled == val:
            return
        self.warp_enabled = val
        self.warp_quad = None
        self._warp_timer.stop()
        if not val and self.drag and self.drag.get("type") == "warp_pt":
            self.drag = None
        if val:
            self._warp_sync()
        self.update()

    def _text_warp_box(self):
        """Aktif metnin rasterleştirilecek kutusu (görüntü koordinatları)."""
        st = self.text_state
        txt = self.text_edit.toPlainText()
        aa = st.get("aa", self.anti_aliasing)
        fm = QFontMetrics(self._font(1.0, aa=aa))
        lines = txt.split("\n") or [""]
        tw = max(20, max(fm.horizontalAdvance(l.replace("\t", "    ")) for l in lines) + 16)
        th = max(20, fm.lineSpacing() * len(lines) + 12)
        pos = st["pos"]
        return QRectF(pos.x(), pos.y(), tw, th)

    def _warp_target_info(self):
        """Warp edilecek hedefin (tür, sınır kutusu) bilgisini döner; hedef yoksa None."""
        s = self.sel
        if s is not None and self.rubber is None:
            return "sel", QRectF(s.rect)
        if self.shape_editing():
            sh = self.shape
            if sh["kind"] == "line":
                pts = [sh["p0"], sh["p1"]]
            else:
                hp = self._shape_handle_points(sh)
                pts = [hp[k] for k in ("tl", "tr", "br", "bl")]
            pad = max(16, int(self.size * 2 + 12))
            r = QRectF(min(p.x() for p in pts), min(p.y() for p in pts),
                       max(p.x() for p in pts) - min(p.x() for p in pts),
                       max(p.y() for p in pts) - min(p.y() for p in pts))
            box = QRectF(r.adjusted(-pad, -pad, pad, pad).toAlignedRect())
            return "shape", box
        if self.text_edit is not None and self.text_state is not None \
                and self.text_edit.toPlainText().strip():
            return "text", self._text_warp_box()
        return None

    @staticmethod
    def _rect_corners(r):
        return [QPointF(r.topLeft()), QPointF(r.topRight()),
                QPointF(r.bottomRight()), QPointF(r.bottomLeft())]

    def _warp_sync(self):
        """Yeşil dörtgeni hedefin güncel durumuyla senkronlar.
        - Obje taşındıysa dörtgen aynı miktarda taşınır (şekli korunur).
        - Obje boyutlandırıldı/döndürüldü/değişti ise dörtgen yeni sınırlara oturur.
        Güncel dörtgen sözlüğünü (veya None) döner."""
        if not self.warp_enabled:
            self.warp_quad = None
            return None
        info = self._warp_target_info()
        q = self.warp_quad
        if info is None:
            self.warp_quad = None
            return None
        kind, box = info

        if kind == "sel":
            s = self.sel
            key = s.image.cacheKey() if s.image is not None else None
            same = (q is not None and q["kind"] == "sel" and q["sel"] is s
                    and q["img_key"] == key)
            if same and s.image is None and q["rect_size"] != (s.rect.width(), s.rect.height()):
                same = False
            if same:
                dx = s.rect.x() - q["rect_pos"][0]
                dy = s.rect.y() - q["rect_pos"][1]
                if dx or dy:
                    for p in q["pts"]:
                        p.setX(p.x() + dx)
                        p.setY(p.y() + dy)
                    q["base_origin"] = QPointF(q["base_origin"].x() + dx,
                                               q["base_origin"].y() + dy)
                    q["rect_pos"] = (s.rect.x(), s.rect.y())
                return q
            self.warp_quad = {
                "kind": "sel", "sel": s,
                "pts": self._rect_corners(box),
                "base": s.image.copy() if s.image is not None else None,
                "base_origin": QPointF(s.rect.topLeft()),
                "img_key": key,
                "rect_pos": (s.rect.x(), s.rect.y()),
                "rect_size": (s.rect.width(), s.rect.height()),
            }
            return self.warp_quad

        sig = (box.x(), box.y(), box.width(), box.height())
        if q is not None and q["kind"] == kind and q.get("sig") == sig:
            return q
        self.warp_quad = {"kind": kind, "pts": self._rect_corners(box),
                          "box": box, "sig": sig}
        return self.warp_quad

    def _warp_register_sel(self, q, base, origin):
        """Hedef (şekil/metin) seçime dönüştürüldükten sonra dörtgeni seçime bağlar."""
        s = self.sel
        q["kind"] = "sel"
        q["sel"] = s
        q["base"] = base
        q["base_origin"] = QPointF(origin)
        q["img_key"] = s.image.cacheKey()
        q["rect_pos"] = (s.rect.x(), s.rect.y())
        q["rect_size"] = (s.rect.width(), s.rect.height())
        q.pop("box", None)
        q.pop("sig", None)

    def _warp_materialize(self):
        """Warp için hedefi (seçim / şekil / metin) kaldırılmış bir görüntüye çevirir."""
        q = self._warp_sync()
        if q is None:
            return False
        kind = q["kind"]

        if kind == "sel":
            s = self.sel
            if s.image is None:
                self._ensure_lifted()
                q["base"] = s.image.copy()
                q["base_origin"] = QPointF(s.rect.topLeft())
                q["img_key"] = s.image.cacheKey()
                q["rect_pos"] = (s.rect.x(), s.rect.y())
                q["rect_size"] = (s.rect.width(), s.rect.height())
            return True

        box = q["box"].toAlignedRect()
        if box.width() < 1 or box.height() < 1:
            return False

        if kind == "shape" and self.shape is not None:
            temp = QImage(box.size(), FMT)
            temp.fill(TRANSPARENT)
            tp = QPainter(temp)
            tp.translate(-box.x(), -box.y())
            tp.setOpacity(self.opacity)
            self.paint_shape(tp, self.shape)
            tp.end()
            self.shape = None
            self.begin_edit()
            sel = Selection(QRect(box))
            sel.image = temp
            sel.layer = self.doc.current
            self.sel = sel
            self._warp_register_sel(q, temp.copy(), box.topLeft())
            self.selectionChanged.emit(sel.rect.size())
            self.update()
            return True

        if kind == "text" and self.text_edit is not None and self.text_state is not None:
            txt = self.text_edit.toPlainText()
            st = self.text_state
            aa = st.get("aa", self.anti_aliasing)
            f = self._font(1.0, aa=aa)
            temp = QImage(box.size(), FMT)
            temp.fill(TRANSPARENT)
            tp = QPainter(temp)
            tp.setOpacity(self.opacity)
            tp.setRenderHint(QPainter.RenderHint.TextAntialiasing, aa)
            tp.setRenderHint(QPainter.RenderHint.Antialiasing, aa)
            tp.setFont(f)
            flags = Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop
            area = QRectF(0, 0, box.width(), box.height())
            if self.tf["opaque"]:
                tp.fillRect(area, st["bg"])
            tp.setPen(st["fg"])
            tp.drawText(area, flags, txt)
            tp.end()

            ed, grip = self.text_edit, self.text_grip
            self.text_edit = None
            self.text_grip = None
            self.text_state = None
            ed.hide()
            ed.deleteLater()
            if grip is not None:
                grip.hide()
                grip.deleteLater()

            self.begin_edit()
            sel = Selection(QRect(box))
            sel.image = temp
            sel.layer = self.doc.current
            self.sel = sel
            self._warp_register_sel(q, temp.copy(), box.topLeft())
            self.selectionChanged.emit(sel.rect.size())
            self.update()
            return True
        return False

    WARP_PREVIEW_PIXELS = 450_000      # sürüklerken hedef çıktı piksel sayısı

    def _warp_render(self, aa, preview=False):
        """Dörtgenin güncel köşelerine göre seçim görüntüsünü orijinalden yeniden üretir.
        preview=True: büyük çıktılar düşük çözünürlükte üretilir (rect tam boyutta kalır,
        paintEvent görüntüyü rect'e ölçekleyerek çizer). Bırakınca tam kalite render edilir."""
        q = self.warp_quad
        s = self.sel
        if not q or q.get("kind") != "sel" or s is None or q.get("base") is None:
            return
        o = q["base_origin"]
        local = [QPointF(p.x() - o.x(), p.y() - o.y()) for p in q["pts"]]
        fmin_x = math.floor(min(p.x() for p in local))
        fmin_y = math.floor(min(p.y() for p in local))
        fw = max(1, int(math.ceil(max(p.x() for p in local)) - fmin_x))
        fh = max(1, int(math.ceil(max(p.y() for p in local)) - fmin_y))

        k = 1.0
        if preview and fw * fh > self.WARP_PREVIEW_PIXELS:
            k = math.sqrt(fw * fh / float(self.WARP_PREVIEW_PIXELS))

        if k > 1.0:
            small = [QPointF((p.x() - fmin_x) / k, (p.y() - fmin_y) / k) for p in local]
            warped, _ = warp_quad_image(q["base"], small, aa=False)
            s.image = warped
        else:
            warped, off = warp_quad_image(q["base"], local, aa=aa)
            s.image = warped
            fmin_x, fmin_y = off.x(), off.y()
            fw, fh = warped.width(), warped.height()

        s.rect = QRect(int(round(o.x())) + int(fmin_x), int(round(o.y())) + int(fmin_y), fw, fh)
        q["img_key"] = s.image.cacheKey()
        q["rect_pos"] = (s.rect.x(), s.rect.y())
        q["rect_size"] = (s.rect.width(), s.rect.height())
        self.selectionChanged.emit(s.rect.size())

    def _warp_flush(self):
        q = self.warp_quad
        if q and q.get("dirty"):
            q["dirty"] = False
            self._warp_render(aa=False, preview=True)
            self.update()

    def _warp_handle_hit(self, pos):
        """pos: widget koordinatı. Köşe indeksi (0..3) veya None."""
        q = self._warp_sync()
        if not q:
            return None
        ip = self.to_img(QPointF(pos))
        tol = 10.0 / max(0.01, self.zoom)
        best, best_d = None, None
        for idx, pt in enumerate(q["pts"]):
            d = math.hypot(pt.x() - ip.x(), pt.y() - ip.y())
            if d <= tol * 1.5 and (best_d is None or d < best_d):
                best, best_d = idx, d
        return best

    def _warp_drag_to(self, idx, ip):
        q = self.warp_quad
        if not q or q.get("kind") != "sel" or self.sel is None:
            return
        W, H = self.doc.width, self.doc.height
        x = max(-2.0 * W, min(3.0 * W, ip.x()))
        y = max(-2.0 * H, min(3.0 * H, ip.y()))
        q["pts"][idx] = QPointF(x, y)
        q["dirty"] = True                # render, zamanlayıcıyla birleştirilir
        if not self._warp_timer.isActive():
            self._warp_timer.start()

    def _paint_warp_overlay(self, p):
        q = self._warp_sync()
        if not q:
            return
        z = self.zoom
        pts = [QPointF(MARGIN + a.x() * z, MARGIN + a.y() * z) for a in q["pts"]]
        green = QColor(22, 163, 74)
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(green, 1.5, Qt.PenStyle.DashLine))
        p.drawPolygon(QPolygonF(pts))

        # İç ızgara: gerçek perspektif eşlemesiyle (düz çizgiler düz kalır)
        h = solve_homography([(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)],
                             [(a.x(), a.y()) for a in pts])
        if h is not None:
            p.setPen(QPen(QColor(22, 163, 74, 110), 1, Qt.PenStyle.DotLine))
            for t in (1 / 3, 2 / 3):
                for (u0, v0, u1, v1) in ((t, 0.0, t, 1.0), (0.0, t, 1.0, t)):
                    a0 = apply_homography(h, u0, v0)
                    a1 = apply_homography(h, u1, v1)
                    if a0 and a1:
                        p.drawLine(QPointF(*a0), QPointF(*a1))

        p.setPen(QPen(green, 2))
        p.setBrush(QColor("#ffffff"))
        for a in pts:
            p.drawEllipse(a, 5.5, 5.5)
        p.restore()

    def set_zoom(self, z):
        z = max(ZOOM_LEVELS[0], min(ZOOM_LEVELS[-1], z))
        if abs(z - self.zoom) < 1e-9:
            return
        self.zoom = z
        self.update_size()
        self._reposition_text()
        self.invalidate()
        self.zoomChanged.emit(z)

    def zoom_to(self, z, widget_pos=None):
        if widget_pos is None:
            vp = self.scroll.viewport()
            widget_pos = self.mapFromGlobal(vp.mapToGlobal(vp.rect().center()))
            widget_pos = QPointF(widget_pos)
        anchor = self.to_img(QPointF(widget_pos))
        vp_pos = self.mapTo(self.scroll.viewport(), QPointF(widget_pos).toPoint())
        old = self.zoom
        self.set_zoom(z)
        if abs(self.zoom - old) < 1e-9:
            return
        nx = MARGIN + anchor.x() * self.zoom - vp_pos.x()
        ny = MARGIN + anchor.y() * self.zoom - vp_pos.y()
        QTimer.singleShot(0, lambda: (
            self.scroll.horizontalScrollBar().setValue(int(nx)),
            self.scroll.verticalScrollBar().setValue(int(ny))))

    def zoom_steps(self, steps, widget_pos=None):
        z = self.zoom
        n = int(abs(steps)) or 1
        for _ in range(n):
            if steps > 0:
                z = next((l for l in ZOOM_LEVELS if l > z + 1e-9), ZOOM_LEVELS[-1])
            else:
                z = next((l for l in reversed(ZOOM_LEVELS) if l < z - 1e-9),
                         ZOOM_LEVELS[0])
        self.zoom_to(z, widget_pos)

    def fit_to_window(self):
        vp = self.scroll.viewport()
        zw = (vp.width() - MARGIN - PAD) / max(1, self.doc.width)
        zh = (vp.height() - MARGIN - PAD) / max(1, self.doc.height)
        self.set_zoom(min(zw, zh))

    def set_tool(self, tool):
        if tool == self.tool:
            return
        self.finish_pending()
        self.commit_text()
        self.commit_selection()
        self.tool = tool
        cur = {"text": Qt.CursorShape.IBeamCursor,
               "picker": Qt.CursorShape.PointingHandCursor,
               "magnifier": Qt.CursorShape.WhatsThisCursor}.get(
                   tool, Qt.CursorShape.CrossCursor)
        self.tool_cursor = cur
        self.setCursor(cur)

    def paintEvent(self, ev):
        p = QPainter(self)
        z = self.zoom
        W, H = self.doc.width, self.doc.height
        target = QRect(MARGIN, MARGIN, int(round(W * z)), int(round(H * z)))
        exposed = ev.rect().intersected(target)
        if not exposed.isEmpty():
            p.fillRect(exposed, QBrush(self.checker))
            src = QRectF((exposed.x() - MARGIN) / z, (exposed.y() - MARGIN) / z,
                         exposed.width() / z, exposed.height() / z)
            p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, z < 1 and self.anti_aliasing)
            p.drawImage(QRectF(exposed), self.composite(), src)
        if self.show_grid:
            self._paint_grid(p, ev.rect(), target)
        p.save()
        p.setClipRect(target)
        p.translate(MARGIN, MARGIN)
        p.scale(z, z)
        if self.sel is not None and self.sel.image is not None:
            p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, self.anti_aliasing)
            p.drawImage(self.sel.rect, self.sel.image)
        if self.shape is not None:
            p.save()
            p.setOpacity(self.opacity)
            self.paint_shape(p, self.shape)
            p.restore()
        self._paint_selection_outline(p)
        p.restore()
        self._paint_shape_handles(p)
        self._paint_warp_overlay(p)
        self._paint_sel_handles(p)
        self._paint_sel_rot_handle(p)
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setPen(QPen(QColor(TH.border_strong), 1))
        p.setBrush(QColor(TH.surface))
        for r in self.handle_rects().values():
            p.drawRoundedRect(QRectF(r).adjusted(.5, .5, -.5, -.5), 2, 2)
        p.restore()
        d = self.drag
        if d and d["type"] == "canvas" and d.get("rect"):
            x0, y0, x1, y1 = d["rect"]
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(TH.accent), 1, Qt.PenStyle.DashLine))
            p.drawRect(QRectF(MARGIN + x0 * z, MARGIN + y0 * z,
                              (x1 - x0) * z, (y1 - y0) * z))
        if self.text_edit is not None:
            p.setPen(QPen(QColor(TH.accent), 1, Qt.PenStyle.DashLine))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRect(self.text_edit.geometry().adjusted(-1, -1, 1, 1))
        p.end()

    def _paint_grid(self, p, exposed, target):
        """Her yakınlıkta çalışan ızgara: piksel ızgarası (>=6x) ya da seyrek adımlı ızgara."""
        z = self.zoom
        W, H = self.doc.width, self.doc.height
        step = 1
        for cand in (1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 50, 64, 100, 128, 200, 256,
                     500, 512, 1000, 1024, 2000, 4096):
            step = cand
            if cand * z >= 10:
                break
        clip = exposed.intersected(target.adjusted(0, 0, 1, 1))
        if clip.isEmpty():
            return
        i0 = max(0, int(math.floor((clip.left() - MARGIN) / (z * step))))
        i1 = min(W // step, int(math.ceil((clip.right() - MARGIN) / (z * step))))
        j0 = max(0, int(math.floor((clip.top() - MARGIN) / (z * step))))
        j1 = min(H // step, int(math.ceil((clip.bottom() - MARGIN) / (z * step))))
        left, right = MARGIN, MARGIN + W * z
        top, bottom = MARGIN, MARGIN + H * z
        lines = []
        for i in range(i0, i1 + 1):
            x = MARGIN + i * step * z
            lines.append(QLineF(x, top, x, bottom))
        for j in range(j0, j1 + 1):
            y = MARGIN + j * step * z
            lines.append(QLineF(left, y, right, y))
        if not lines:
            return
        p.save()
        p.setClipRect(target.adjusted(0, 0, 1, 1))
        p.setRenderHint(QPainter.RenderHint.Antialiasing, False)
        p.setPen(QPen(QColor(255, 255, 255, 120), 0))
        p.drawLines([QLineF(l.x1() + 1, l.y1() + 1, l.x2() + 1, l.y2() + 1) for l in lines])
        p.setPen(QPen(QColor(90, 90, 90, 150), 0))
        p.drawLines(lines)
        p.restore()

    # ------------------------------------------------------------------
    # Düzenlenebilir şekil: taşı / boyutlandır / döndür
    # ------------------------------------------------------------------
    def shape_editing(self):
        s = self.shape
        return s is not None and bool(s.get("editing"))

    @staticmethod
    def _rot_pt(pt, c, ang):
        a = math.radians(ang)
        dx, dy = pt.x() - c.x(), pt.y() - c.y()
        return QPointF(c.x() + dx * math.cos(a) - dy * math.sin(a),
                       c.y() + dx * math.sin(a) + dy * math.cos(a))

    @staticmethod
    def _dist_to_segment(p, a, b):
        dx, dy = b.x() - a.x(), b.y() - a.y()
        l2 = dx * dx + dy * dy
        if l2 == 0:
            return math.hypot(p.x() - a.x(), p.y() - a.y())
        t = max(0.0, min(1.0, ((p.x() - a.x()) * dx + (p.y() - a.y()) * dy) / l2))
        return math.hypot(p.x() - (a.x() + t * dx), p.y() - (a.y() + t * dy))

    @staticmethod
    def _shape_frame(s):
        r = QRectF(s["p0"], s["p1"]).normalized()
        return r.center(), r.width(), r.height(), s.get("angle", 0.0)

    def _shape_handle_points(self, s):
        z = self.zoom
        off = ROT_OFFSET / z
        if s["kind"] == "line":
            p0, p1 = s["p0"], s["p1"]
            mid = QPointF((p0.x() + p1.x()) / 2, (p0.y() + p1.y()) / 2)
            dx, dy = p1.x() - p0.x(), p1.y() - p0.y()
            ln = math.hypot(dx, dy) or 1.0
            nx, ny = dy / ln, -dx / ln
            if ny > 1e-9 or (abs(ny) <= 1e-9 and nx < 0):
                nx, ny = -nx, -ny
            rot = QPointF(mid.x() + nx * off, mid.y() + ny * off)
            if MARGIN + rot.y() * z < 8:
                rot = QPointF(mid.x() - nx * off, mid.y() - ny * off)
            return {"p0": QPointF(p0), "p1": QPointF(p1), "rot": rot}
        c, w, h, ang = self._shape_frame(s)
        hw, hh = w / 2, h / 2

        def P(u, v):
            return self._rot_pt(QPointF(c.x() + u, c.y() + v), c, ang)
        rot = P(0, -hh - off)
        if MARGIN + rot.y() * z < 8:
            rot = P(0, hh + off)
        return {"tl": P(-hw, -hh), "t": P(0, -hh), "tr": P(hw, -hh),
                "r": P(hw, 0), "br": P(hw, hh), "b": P(0, hh),
                "bl": P(-hw, hh), "l": P(-hw, 0), "rot": rot}

    def _shape_view_points(self, s):
        """Tutamaç noktaları; tuval dışına taşanlar görünür alana çekilir."""
        z = self.zoom
        lo_x, lo_y = (5.0 - MARGIN) / z, (5.0 - MARGIN) / z
        hi_x = (self.width() - 5.0 - MARGIN) / z
        hi_y = (self.height() - 5.0 - MARGIN) / z
        out = {}
        for k, q in self._shape_handle_points(s).items():
            out[k] = QPointF(min(max(q.x(), lo_x), hi_x), min(max(q.y(), lo_y), hi_y))
        return out

    def _shape_hit(self, s, ip):
        z = self.zoom
        tol = 8.0 / z
        pts = self._shape_view_points(s)
        for k in ["rot"] + [k for k in pts if k != "rot"]:
            q = pts[k]
            if abs(q.x() - ip.x()) <= tol and abs(q.y() - ip.y()) <= tol:
                return k
        if s["kind"] == "line":
            d = self._dist_to_segment(ip, s["p0"], s["p1"])
            return "body" if d <= max(tol, self.size / 2.0 + 2.0 / z) else None
        c, w, h, ang = self._shape_frame(s)
        q = self._rot_pt(ip, c, -ang)
        r = QRectF(c.x() - w / 2, c.y() - h / 2, w, h).adjusted(-tol, -tol, tol, tol)
        return "body" if r.contains(q) else None

    def _begin_shape_edit_drag(self, ip):
        s = self.shape
        hit = self._shape_hit(s, ip)
        if hit is None:
            return False
        if hit == "body":
            self.drag = {"type": "shape_move", "start": QPointF(ip),
                         "p0": QPointF(s["p0"]), "p1": QPointF(s["p1"])}
        elif hit == "rot":
            if s["kind"] == "line":
                c = QPointF((s["p0"].x() + s["p1"].x()) / 2,
                            (s["p0"].y() + s["p1"].y()) / 2)
            else:
                c = QPointF(self._shape_frame(s)[0])
            self.drag = {"type": "shape_rot", "c": c,
                         "a0": math.degrees(math.atan2(ip.y() - c.y(), ip.x() - c.x())),
                         "p0": QPointF(s["p0"]), "p1": QPointF(s["p1"]),
                         "angle": s.get("angle", 0.0)}
        elif s["kind"] == "line":
            tp = self._shape_handle_points(s).get(hit)
            off = QPointF(tp.x() - ip.x(), tp.y() - ip.y()) if tp is not None else QPointF(0, 0)
            self.drag = {"type": "shape_pt", "key": hit, "off": off}
        else:
            c, w, h, ang = self._shape_frame(s)
            tp = self._shape_handle_points(s).get(hit)
            off = QPointF(tp.x() - ip.x(), tp.y() - ip.y()) if tp is not None else QPointF(0, 0)
            self.drag = {"type": "shape_resize", "key": hit, "c": QPointF(c),
                         "w": w, "h": h, "ang": ang, "off": off}
        return True

    def _shape_resize_to(self, d, ip, shift):
        off = d.get("off")
        if off is not None:
            ip = QPointF(ip.x() + off.x(), ip.y() + off.y())
        s = self.shape
        c, w, h, ang, key = d["c"], d["w"], d["h"], d["ang"], d["key"]
        m = self._rot_pt(ip, c, -ang)
        lx, ly = m.x() - c.x(), m.y() - c.y()
        xl, xr, yt, yb = -w / 2, w / 2, -h / 2, h / 2
        if "l" in key:
            xl = lx
        if "r" in key:
            xr = lx
        if "t" in key:
            yt = ly
        if "b" in key:
            yb = ly
        if shift and len(key) == 2 and w > 1e-6 and h > 1e-6:
            sc = max(abs(xr - xl) / w, abs(yb - yt) / h)
            if "l" in key:
                xl = xr - w * sc
            else:
                xr = xl + w * sc
            if "t" in key:
                yt = yb - h * sc
            else:
                yb = yt + h * sc
        nw, nh = max(1.0, abs(xr - xl)), max(1.0, abs(yb - yt))
        wc = self._rot_pt(QPointF(c.x() + (xl + xr) / 2, c.y() + (yt + yb) / 2),
                          c, ang)
        s["p0"] = QPointF(wc.x() - nw / 2, wc.y() - nh / 2)
        s["p1"] = QPointF(wc.x() + nw / 2, wc.y() + nh / 2)

    def _resize_cursor(self, key, ang=0.0):
        base = {"r": 0, "br": 45, "b": 90, "bl": 135, "l": 180, "tl": 225,
                "t": 270, "tr": 315}[key]
        i = int(round(((base + ang) % 180.0) / 45.0)) % 4
        return (Qt.CursorShape.SizeHorCursor, Qt.CursorShape.SizeFDiagCursor,
                Qt.CursorShape.SizeVerCursor, Qt.CursorShape.SizeBDiagCursor)[i]

    def _draw_rot_knob(self, p, anchor, knob):
        blue = QColor(TH.accent)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(blue, 1))
        p.drawLine(anchor, knob)
        p.setBrush(blue)
        p.setPen(QPen(QColor(TH.surface), 1.5))
        p.drawEllipse(knob, 8, 8)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(TH.accent_text), 1.5))
        p.drawArc(QRectF(knob.x() - 3.5, knob.y() - 3.5, 7, 7), 40 * 16, 280 * 16)

    def _paint_shape_handles(self, p):
        if not self.shape_editing():
            return
        s, z = self.shape, self.zoom
        true_pts = {k: QPointF(MARGIN + q.x() * z, MARGIN + q.y() * z)
                    for k, q in self._shape_handle_points(s).items()}
        view = {k: QPointF(MARGIN + q.x() * z, MARGIN + q.y() * z)
                for k, q in self._shape_view_points(s).items()}
        blue = QColor(TH.accent)
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(blue, 1, Qt.PenStyle.DashLine))
        if s["kind"] == "line":
            a, b = true_pts["p0"], true_pts["p1"]
            anchor = self._clamp_w(QPointF((a.x() + b.x()) / 2, (a.y() + b.y()) / 2))
            keys = ("p0", "p1")
        else:
            p.drawPolygon(QPolygonF([true_pts[k] for k in ("tl", "tr", "br", "bl")]))

            def _d(a, b):
                return math.hypot(a.x() - b.x(), a.y() - b.y())
            anchor = view["t"] if _d(view["rot"], view["t"]) <= _d(view["rot"], view["b"]) \
                else view["b"]
            keys = ("tl", "t", "tr", "r", "br", "b", "bl", "l")
        self._draw_rot_knob(p, anchor, view["rot"])
        p.setPen(QPen(blue, 1.4))
        p.setBrush(QColor(TH.surface))
        for k in keys:
            q = view[k]
            p.drawRoundedRect(QRectF(q.x() - 4.5, q.y() - 4.5, 9, 9), 2.5, 2.5)
        p.restore()

    def _sel_handle_points(self):
        s = self.sel
        if s is None or self.rubber is not None:
            return {}
        r = QRectF(s.rect)
        cx, cy = r.center().x(), r.center().y()
        return {
            "tl": QPointF(r.left(), r.top()),
            "t": QPointF(cx, r.top()),
            "tr": QPointF(r.right(), r.top()),
            "r": QPointF(r.right(), cy),
            "br": QPointF(r.right(), r.bottom()),
            "b": QPointF(cx, r.bottom()),
            "bl": QPointF(r.left(), r.bottom()),
            "l": QPointF(r.left(), cy),
        }

    def _sel_handle_wpoints(self):
        z = self.zoom
        return {k: self._clamp_w(QPointF(MARGIN + q.x() * z, MARGIN + q.y() * z))
                for k, q in self._sel_handle_points().items()}

    def _sel_handle_hit(self, pos):
        if self.sel is None or self.rubber is not None:
            return None
        warp_on = self.warp_enabled and self.warp_quad is not None
        for k, q in self._sel_handle_wpoints().items():
            if warp_on and k in ("tl", "tr", "br", "bl"):
                continue
            if abs(q.x() - pos.x()) <= 8 and abs(q.y() - pos.y()) <= 8:
                return k
        return None

    def _paint_sel_handles(self, p):
        if self.sel is None or self.rubber is not None:
            return
        blue = QColor(TH.accent)
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setPen(QPen(blue, 1.4))
        p.setBrush(QColor(TH.surface))
        warp_on = self.warp_enabled and self.warp_quad is not None
        for key, q in self._sel_handle_wpoints().items():
            if warp_on and key in ("tl", "tr", "br", "bl"):
                continue
            p.drawRoundedRect(QRectF(q.x() - 4.5, q.y() - 4.5, 9, 9), 2.5, 2.5)
        p.restore()

    def _sel_resize_to(self, d, ip, shift):
        off = d.get("off")
        if off is not None:
            ip = QPointF(ip.x() + off.x(), ip.y() + off.y())
        orig = d["orig_rect"]
        key = d["key"]
        xl, xr = orig.left(), orig.right()
        yt, yb = orig.top(), orig.bottom()
        ow, oh = max(1.0, orig.width()), max(1.0, orig.height())
        if "l" in key:
            xl = min(ip.x(), xr - 1.0)
        if "r" in key:
            xr = max(ip.x(), xl + 1.0)
        if "t" in key:
            yt = min(ip.y(), yb - 1.0)
        if "b" in key:
            yb = max(ip.y(), yt + 1.0)
        if shift and len(key) == 2:
            sc = max(abs(xr - xl) / ow, abs(yb - yt) / oh)
            if "l" in key:
                xl = xr - ow * sc
            else:
                xr = xl + ow * sc
            if "t" in key:
                yt = yb - oh * sc
            else:
                yb = yt + oh * sc
        nw = max(1, int(round(xr - xl)))
        nh = max(1, int(round(yb - yt)))
        nx = int(round(xr - nw)) if ("l" in key and len(key) == 1) or (
            "l" in key and shift) else int(round(xl))
        ny = int(round(yb - nh)) if ("t" in key and len(key) == 1) or (
            "t" in key and shift) else int(round(yt))
        scaled = d["base"].scaled(
            nw, nh, Qt.AspectRatioMode.IgnoreAspectRatio, self._xform_mode()
        ).convertToFormat(FMT)
        self.sel.image = scaled
        self.sel.rect = QRect(nx, ny, nw, nh)
        self.selectionChanged.emit(self.sel.rect.size())

    def _sel_rot_handle(self):
        s = self.sel
        if s is None or self.rubber is not None:
            return None
        z = self.zoom
        cx = MARGIN + (s.rect.x() + s.rect.width() / 2.0) * z
        top = MARGIN + s.rect.y() * z
        if top - ROT_OFFSET >= 8:
            return self._clamp_w(QPointF(cx, top)), self._clamp_w(QPointF(cx, top - ROT_OFFSET))
        bottom = MARGIN + (s.rect.y() + s.rect.height()) * z
        return self._clamp_w(QPointF(cx, bottom)), self._clamp_w(QPointF(cx, bottom + ROT_OFFSET))

    def _paint_sel_rot_handle(self, p):
        hp = self._sel_rot_handle()
        if hp is None:
            return
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        self._draw_rot_knob(p, hp[0], hp[1])
        p.restore()

    def _paint_selection_outline(self, p):
        white = QPen(QColor("white"), 0)
        black = QPen(QColor("black"), 0, Qt.PenStyle.DashLine)
        p.setBrush(Qt.BrushStyle.NoBrush)
        items = []
        if self.rubber is not None:
            items.append(self.rubber)
        elif self.sel is not None:
            s = self.sel
            if s.path is not None and s.image is None:
                items.append(s.path.translated(s.rect.x(), s.rect.y()))
            else:
                items.append(QRectF(s.rect))
        for it in items:
            for pen in (white, black):
                p.setPen(pen)
                if isinstance(it, QPainterPath):
                    p.drawPath(it)
                else:
                    p.drawRect(it)

    def _build_shape_pen_and_brush(self, fg, bg, width=None, aa=False):
        stroke_w = max(1, int(self.size if width is None else width))
        out_mode = self.shape_outline_mode
        fill_mode = self.shape_fill_mode

        if out_mode == "none" and fill_mode == "none":
            out_mode = "solid"

        if out_mode == "none":
            stroke = Qt.PenStyle.NoPen
        elif out_mode == "brush":
            tex = make_brush_texture(self.shape_outline_brush, fg, width, aa=aa)
            stroke = QPen(QBrush(tex), width, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        else:
            stroke = QPen(fg, width, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)

        if fill_mode == "none":
            brush = Qt.BrushStyle.NoBrush
        elif fill_mode == "brush":
            tex = make_brush_texture(self.shape_fill_brush, bg, width, aa=aa)
            brush = QBrush(tex)
        else:
            brush = QBrush(bg)

        return stroke, brush

    def paint_shape(self, p, s):
        kind, fg, bg = s["kind"], s["fg"], s["bg"]
        w = max(1, int(s.get("width", self.size)))
        aa = s.get("aa", self.anti_aliasing)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, aa)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, aa)
        stroke, brush = self._build_shape_pen_and_brush(fg, bg, width=w, aa=aa)

        if kind == "line":
            if stroke == Qt.PenStyle.NoPen:
                stroke = QPen(fg, max(1, self.size), Qt.PenStyle.SolidLine,
                              Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
            p.setPen(stroke)
            p.drawLine(s["p0"], s["p1"])
            return
        if kind == "curve":
            if stroke == Qt.PenStyle.NoPen:
                stroke = QPen(fg, max(1, self.size), Qt.PenStyle.SolidLine,
                              Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
            path = QPainterPath(s["p0"])
            c1 = s.get("c1", s["p1"])
            c2 = s.get("c2", c1)
            path.cubicTo(c1, c2, s["p1"])
            p.setPen(stroke)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawPath(path)
            return

        p.setPen(stroke)
        p.setBrush(brush)
        if kind == "polygon":
            if s.get("closed"):
                p.drawPolygon(QPolygonF(s["pts"]))
            else:
                p.setBrush(Qt.BrushStyle.NoBrush)
                if stroke == Qt.PenStyle.NoPen:
                    stroke = QPen(fg, max(1, self.size), Qt.PenStyle.SolidLine,
                                  Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
                p.setPen(stroke)
                p.drawPolyline(QPolygonF(s["pts"] + [s["cur"]]))
            return
        r = QRectF(s["p0"], s["p1"]).normalized()
        ang = s.get("angle", 0.0)
        if ang:
            cc = r.center()
            p.translate(cc)
            p.rotate(ang)
            p.translate(-cc)
        p.drawPath(shape_path(kind, r))

    def _constrain(self, p0, p1, kind, shift):
        if not shift:
            return p1
        dx, dy = p1.x() - p0.x(), p1.y() - p0.y()
        if kind in ("line", "curve"):
            ang = round(math.atan2(dy, dx) / (math.pi / 4)) * (math.pi / 4)
            d = math.hypot(dx, dy)
            return QPointF(p0.x() + d * math.cos(ang), p0.y() + d * math.sin(ang))
        m = max(abs(dx), abs(dy))
        return QPointF(p0.x() + math.copysign(m, dx or 1),
                       p0.y() + math.copysign(m, dy or 1))

    def commit_shape(self):
        s, self.shape = self.shape, None
        if not s:
            return
        if s["kind"] == "polygon":
            if len(s["pts"]) < 2:
                self.update()
                return
            s["closed"] = True
        self.begin_edit()
        p = QPainter(self.cur_layer().image)
        p.setOpacity(self.opacity)
        self.paint_shape(p, s)
        p.end()
        self.invalidate()
        self.edited.emit()

    def cancel_pending(self):
        self.shape = None
        self.rubber = None
        self.drag = None
        self.air_timer.stop()
        self.stroke_buf = None
        self.overlay = None
        if self.text_grip is not None:
            self.text_grip.deleteLater()
            self.text_grip = None
        if self.text_edit is not None:
            self.text_edit.deleteLater()
            self.text_edit = None
        self.text_state = None
        self.invalidate()

    def finish_pending(self):
        s = self.shape
        if s is not None:
            if s.get("editing"):
                self.commit_shape()
            elif s["kind"] == "polygon" and len(s["pts"]) >= 3:
                self.commit_shape()
            elif s["kind"] == "curve" and s.get("stage", 0) >= 1:
                self.commit_shape()
            else:
                self.shape = None
                self.update()

    @staticmethod
    def _stamps(a, b, step):
        dx, dy = b.x() - a.x(), b.y() - a.y()
        n = max(1, int(math.hypot(dx, dy) / max(0.5, step)))
        for i in range(1, n + 1):
            t = i / n
            yield QPointF(a.x() + dx * t, a.y() + dy * t)

    def _spray(self, p, c, fg, radius, count, penw, jitter_alpha=False):
        for _ in range(count):
            ang = random.random() * 2 * math.pi
            rad = radius * math.sqrt(random.random())
            col = QColor(fg)
            if jitter_alpha:
                col.setAlphaF(random.uniform(0.4, 1.0) * fg.alphaF())
            p.setPen(QPen(col, penw, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawPoint(QPointF(c.x() + math.cos(ang) * rad,
                                c.y() + math.sin(ang) * rad))

    def _paint_brush(self, p, a, b, fg):
        k, s = self.brush_kind, float(self.size)
        aa = self.anti_aliasing
        p.setRenderHint(QPainter.RenderHint.Antialiasing, aa)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, aa)
        if k == "brush":
            p.setPen(QPen(fg, s, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap,
                          Qt.PenJoinStyle.RoundJoin))
            p.drawLine(a, b) if a != b else p.drawPoint(a)
        elif k in ("calli1", "calli2"):
            n = max(s, 3.0)
            d = QPointF(n / 2, -n / 2) if k == "calli1" else QPointF(n / 2, n / 2)
            p.setPen(QPen(fg, 1))
            p.setBrush(QBrush(fg))
            p.drawPolygon(QPolygonF([a + d, a - d, b - d, b + d]))
            p.drawLine(a + d, a - d)
            p.drawLine(b + d, b - d)
        elif k == "airbrush":
            r = s * 1.5 + 3
            for c in self._stamps(a, b, r / 3):
                self._spray(p, c, fg, r, int(r * 1.2) + 2, 1)
        elif k == "crayon":
            r = s * 1.2 + 2
            for c in self._stamps(a, b, r / 2):
                self._spray(p, c, fg, r, int(r * 3) + 3, 1.6, True)
        elif k == "natpencil":
            r = s * 0.6 + 1
            for c in self._stamps(a, b, max(1.0, r / 2)):
                self._spray(p, c, fg, r, int(r * 2) + 2, 1.0, True)
        elif k == "marker":
            p.setPen(QPen(fg, s * 1.5 + 2, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.SquareCap, Qt.PenJoinStyle.MiterJoin))
            p.drawLine(a, b) if a != b else p.drawPoint(a)
        elif k == "oil":
            p.setPen(QPen(fg, s * 1.6 + 3, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawLine(a, b) if a != b else p.drawPoint(a)
        elif k == "watercolor":
            p.setPen(QPen(fg, s * 2 + 4, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawLine(a, b) if a != b else p.drawPoint(a)

    def begin_stroke(self, ip, fg, bg):
        self.begin_edit()
        self.drag = {"type": "stroke", "last": ip, "fg": fg, "bg": bg}
        if self.tool == "pencil" or (self.tool == "brush" and self.brush_kind in BUFFERED):
            self.stroke_buf = QImage(self.doc.width, self.doc.height, FMT)
            self.stroke_buf.fill(TRANSPARENT)
            mult = BUFFERED.get(self.brush_kind, 1.0) if self.tool == "brush" else 1.0
            self.overlay = (self.doc.current, self.stroke_buf,
                            mult * self.opacity)
        if self.tool == "brush" and self.brush_kind == "airbrush":
            self.air_timer.start()
        self.stroke_to(ip, ip)

    def stroke_to(self, a, b):
        d = self.drag
        fg, bg = d["fg"], d["bg"]
        layer = self.cur_layer()
        target = self.stroke_buf if self.stroke_buf is not None else layer.image
        p = QPainter(target)
        if self.tool != "brush" and self.tool != "pencil" and self.tool != "eraser":
            p.setOpacity(self.opacity)

        if self.tool == "pencil":
            p.setRenderHint(QPainter.RenderHint.Antialiasing, self.anti_aliasing)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QBrush(fg))
            step_size = max(0.5, self.size * 0.3)
            for pt in self._stamps(a, b, step_size):
                rad = self.size / 2.0
                p.drawEllipse(QRectF(pt.x() - rad, pt.y() - rad, self.size, self.size))
        elif self.tool == "eraser":
            p.setRenderHint(QPainter.RenderHint.Antialiasing, self.anti_aliasing)
            if self.doc.current == 0:
                p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
            else:
                p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
            p.setPen(QPen(bg, max(4, self.size * 3), Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            ca, cb = self.pc(a), self.pc(b)
            p.drawLine(ca, cb) if ca != cb else p.drawPoint(ca)
        elif self.tool == "brush":
            p.setOpacity(self.opacity)
            self._paint_brush(p, a, b, fg)
        p.end()
        self.invalidate()

    def _air_tick(self):
        d = self.drag
        if not d or d["type"] != "stroke" or self.tool != "brush":
            self.air_timer.stop()
            return
        p = QPainter(self.cur_layer().image)
        p.setOpacity(self.opacity)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, self.anti_aliasing)
        r = self.size * 1.5 + 3
        self._spray(p, d["last"], d["fg"], r, int(r * 0.6) + 1, 1)
        p.end()
        self.invalidate()

    def end_stroke(self):
        self.air_timer.stop()
        if self.stroke_buf is not None:
            p = QPainter(self.cur_layer().image)
            mult = BUFFERED.get(self.brush_kind, 1.0) if self.tool == "brush" else 1.0
            p.setOpacity(mult * self.opacity)
            p.drawImage(0, 0, self.stroke_buf)
            p.end()
            self.stroke_buf = None
            self.overlay = None
        self.invalidate()
        self.edited.emit()

    def _extract(self, s):
        sub = self.doc.layers[s.layer].image.copy(s.rect)
        if s.path is not None:
            mask = QImage(s.rect.size(), FMT)
            mask.fill(TRANSPARENT)
            mp = QPainter(mask)
            mp.setRenderHint(QPainter.RenderHint.Antialiasing, self.anti_aliasing)
            mp.setBrush(QColor("black"))
            mp.setPen(Qt.PenStyle.NoPen)
            mp.drawPath(s.path)
            mp.end()
            sp = QPainter(sub)
            sp.setCompositionMode(QPainter.CompositionMode.CompositionMode_DestinationIn)
            sp.drawImage(0, 0, mask)
            sp.end()
        return sub

    def _bg_clear_color(self, layer_index):
        """Seçim kaldırılınca boşalan alanın rengi. Katman 0 opaksa arka plan rengi,
        içinde şeffaflık varsa (PNG / arka planı silinmiş görsel) şeffaf bırakılır."""
        if layer_index != 0:
            return QColor("black")
        if image_is_opaque(self.doc.layers[0].image):
            return QColor(self.color2)
        return QColor(TRANSPARENT)

    def lift_selection(self, clear=True):
        s = self.sel
        if s is None or s.image is not None:
            return
        s.layer = self.doc.current
        s.image = self._extract(s)
        if clear:
            layer = self.doc.layers[s.layer]
            col0 = self._bg_clear_color(s.layer)
            lp = QPainter(layer.image)
            if s.layer == 0:
                lp.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
                col = col0
            else:
                lp.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
                col = QColor("black")
            if s.path is not None:
                lp.setClipPath(s.path.translated(s.rect.x(), s.rect.y()))
            lp.fillRect(s.rect, col)
            lp.end()
        s.path = None
        self.invalidate()

    def _apply_to_selection_pixels(self, fn):
        """Seçili alandaki piksellere (varsa serbest seçim maskesini koruyarak) fn(sub_qimg) uygular."""
        if self.sel is None:
            return
        self.begin_edit()
        s = self.sel
        orig_path = QPainterPath(s.path) if s.path is not None else None
        if s.image is None:
            s.layer = self.doc.current
            s.image = self._extract(s)
            col0 = self._bg_clear_color(s.layer)
            lp = QPainter(self.doc.layers[s.layer].image)
            if s.layer == 0:
                lp.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
                col = col0
            else:
                lp.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
                col = QColor("black")
            if orig_path is not None:
                lp.setClipPath(orig_path.translated(s.rect.x(), s.rect.y()))
            lp.fillRect(s.rect, col)
            lp.end()
            s.path = None

        transformed = fn(s.image.copy()).convertToFormat(FMT)
        if orig_path is not None and transformed.size() == s.image.size():
            masked = QImage(transformed.size(), FMT)
            masked.fill(TRANSPARENT)
            mp = QPainter(masked)
            mp.setRenderHint(QPainter.RenderHint.Antialiasing, self.anti_aliasing)
            mp.setClipPath(orig_path)
            mp.drawImage(0, 0, transformed)
            mp.end()
            s.image = masked
            s.path = orig_path
        else:
            s.image = transformed
            s.rect = QRect(s.rect.topLeft(), transformed.size())

        self.selectionChanged.emit(s.rect.size())
        self.invalidate()
        self.edited.emit()

    def invert_selection_colors(self):
        """Seçili alandaki RGB renkleri ters çevirir (alfa kanalını korur)."""
        if self.sel is None:
            return

        def _inv(sub):
            w, h = sub.width(), sub.height()
            out = sub.copy()
            if np is not None:
                bpl = out.bytesPerLine()
                arr = np.frombuffer(memoryview(out.bits()).cast("B"), dtype=np.uint8).reshape(h, bpl // 4, 4).copy()
                px = arr[:, :w, :]
                a = px[:, :, 3]
                mask = a > 0
                for ch in range(3):
                    c = px[:, :, ch].astype(np.int16)
                    px[:, :, ch] = np.where(mask, np.clip(a.astype(np.int16) - c, 0, a.astype(np.int16)), 0).astype(np.uint8)
                return QImage(px.data, w, h, w * 4, FMT).copy()

            mv = memoryview(out.bits()).cast("B").cast("I")
            for i in range(w * h):
                p = mv[i]
                a = (p >> 24) & 0xFF
                if a == 0:
                    continue
                r = max(0, min(a, a - ((p >> 16) & 0xFF)))
                g = max(0, min(a, a - ((p >> 8) & 0xFF)))
                b = max(0, min(a, a - (p & 0xFF)))
                mv[i] = (a << 24) | (r << 16) | (g << 8) | b
            return out

        self._apply_to_selection_pixels(_inv)

    def remove_selection_background(self):
        """Yalnızca seçili alan içinde arka planı kaldırır."""
        if self.sel is None:
            return
        th = self.depth_bg_threshold
        fe = self.depth_feather
        seg = self.ai_segmenter

        def _rm(sub):
            if HAVE_ORT and seg is not None:
                if not seg.is_loaded():
                    seg.try_autoload(DEFAULT_ONNX_MODEL)
                if seg.is_loaded():
                    m = seg.predict_alpha_mask(sub)
                    return apply_mask_to_image(sub, m, threshold=th, feather=fe)
            return remove_background_with_depth(sub, threshold=th, feather=fe)

        self._apply_to_selection_pixels(_rm)

    def commit_selection(self):
        s = self.sel
        if s is None:
            return
        if s.image is not None and 0 <= s.layer < len(self.doc.layers):
            p = QPainter(self.doc.layers[s.layer].image)
            p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, self.anti_aliasing)
            p.drawImage(s.rect.topLeft(), s.image)
            p.end()
        self.sel = None
        self.rubber = None
        self.selectionChanged.emit(None)
        self.invalidate()
        self.edited.emit()

    def select_all(self):
        self.finish_pending()
        self.commit_text()
        self.commit_selection()
        if self.tool not in ("select", "free"):
            self.toolRequested.emit("select")
        self.sel = Selection(self.img_rect())
        self.sel.layer = self.doc.current
        self.selectionChanged.emit(self.sel.rect.size())
        self.update()

    def has_selection(self):
        return self.sel is not None

    def selection_image(self):
        s = self.sel
        if s is None:
            return None
        return s.image.copy() if s.image is not None else self._extract(s)

    def copy_selection(self):
        """Seçimi panoya PNG (alfa korunur) + uygulama içi tam doğruluklu kopya olarak koyar."""
        img = self.selection_image()
        if img is None:
            return
        argb = img.convertToFormat(QImage.Format.Format_ARGB32)
        ba = QByteArray()
        buf = QBuffer(ba)
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        argb.save(buf, "PNG")
        buf.close()
        token = ("%d-%d" % (id(self), random.getrandbits(48))).encode("ascii")
        md = QMimeData()
        md.setImageData(argb)
        md.setData("image/png", ba)
        md.setData(INTERNAL_CLIP_MIME, QByteArray(token))
        self._clip_store = (token, img.convertToFormat(FMT).copy())
        QApplication.clipboard().setMimeData(md)

    def clipboard_has_image(self):
        md = QApplication.clipboard().mimeData()
        return md is not None and (md.hasImage() or md.hasFormat("image/png")
                                   or md.hasFormat(INTERNAL_CLIP_MIME))

    def clipboard_image(self):
        """Panodaki görüntüyü alfa kanalıyla okur (önce uygulama içi kopya, sonra PNG)."""
        cb = QApplication.clipboard()
        md = cb.mimeData()
        if md is None:
            return QImage()
        if md.hasFormat(INTERNAL_CLIP_MIME) and self._clip_store is not None:
            if bytes(md.data(INTERNAL_CLIP_MIME)) == self._clip_store[0]:
                return self._clip_store[1].copy()
        for fmt in ("image/png", "PNG"):
            if md.hasFormat(fmt):
                img = QImage.fromData(md.data(fmt), "PNG")
                if not img.isNull():
                    return img
        return cb.image()

    def delete_selection(self):
        if self.shape_editing():
            self.shape = None
            self.update()
            return
        if self.sel is None:
            return
        self.begin_edit()
        self.lift_selection(True)
        self.sel = None
        self.selectionChanged.emit(None)
        self.invalidate()
        self.edited.emit()

    def cut_selection(self):
        if self.sel is not None:
            self.copy_selection()
            self.delete_selection()

    def paste_image(self, img):
        if img is None or img.isNull():
            return
        self.finish_pending()
        self.commit_text()
        self.commit_selection()
        self.begin_edit()
        W, H = self.doc.width, self.doc.height
        if img.width() > W or img.height() > H:
            r = QMessageBox.question(
                self, APP_NAME, _("The image is larger than the canvas.\n"
                                  "Do you want to enlarge the canvas?"))
            if r == QMessageBox.StandardButton.Yes:
                self.resize_canvas(max(W, img.width()), max(H, img.height()))
                W, H = self.doc.width, self.doc.height
        if self.tool not in ("select", "free"):
            self.toolRequested.emit("select")
        # Görünür alanın sol-üstüne yerleştir (kaydırılmışsa tuvalin görünmeyen yerine değil)
        x = y = 0
        try:
            vp = self.scroll.viewport()
            tl = self.mapFrom(vp, QPoint(0, 0))
            ip0 = self.to_img(QPointF(tl))
            x, y = int(max(0, ip0.x())), int(max(0, ip0.y()))
        except Exception:
            pass
        x = max(0, min(x, W - img.width()))
        y = max(0, min(y, H - img.height()))
        self.sel = Selection(QRect(QPoint(x, y), img.size()))
        self.sel.image = img.convertToFormat(FMT)
        self.sel.layer = self.doc.current
        self.selectionChanged.emit(self.sel.rect.size())
        self.invalidate()

    def _finish_select(self):
        d = self.drag
        self.rubber = None
        ir = self.img_rect()
        if d["free"]:
            path = d["path"]
            path.closeSubpath()
            rect = path.boundingRect().toAlignedRect().intersected(ir)
            if rect.width() < 1 or rect.height() < 1 or len(d["pts"]) < 3:
                self.update()
                return
            self.sel = Selection(rect, path.translated(-rect.x(), -rect.y()))
        else:
            a, b = d["start"], d["cur"]
            x0, x1 = sorted((round(a.x()), round(b.x())))
            y0, y1 = sorted((round(a.y()), round(b.y())))
            rect = QRect(x0, y0, x1 - x0, y1 - y0).intersected(ir)
            if rect.width() < 1 or rect.height() < 1:
                self.selectionChanged.emit(None)
                self.update()
                return
            self.sel = Selection(rect)
        self.sel.layer = self.doc.current
        self.selectionChanged.emit(self.sel.rect.size())
        self.update()

    def trigger_smart_object_select(self, ip):
        self.begin_edit()
        res = advanced_edge_object_detect(self.cur_layer().image, int(ip.x()), int(ip.y()))
        if res:
            rect, _ = res
            self.sel = Selection(rect)
            self.sel.layer = self.doc.current
            self.lift_selection(True)
            self.selectionChanged.emit(self.sel.rect.size())
            self.invalidate()
            self.edited.emit()

    def apply_background_removal_result(self, result_qimg, mask_qimg=None,
                                        threshold=None, feather=None):
        if result_qimg is None or result_qimg.isNull():
            return
        if threshold is not None:
            self.depth_bg_threshold = int(threshold)
        if feather is not None:
            self.depth_feather = int(feather)
        if mask_qimg is not None and not mask_qimg.isNull():
            self.depth_map = mask_qimg.convertToFormat(QImage.Format.Format_Grayscale8)

        self.begin_edit()
        self.cur_layer().image = result_qimg.convertToFormat(FMT)
        self.invalidate()
        self.edited.emit()

    def trigger_remove_background(self, threshold=None, feather=None):
        self.begin_edit()
        layer = self.cur_layer()
        if self.depth_map is None:
            if HAVE_ORT and not self.ai_segmenter.is_loaded():
                self.ai_segmenter.try_autoload(DEFAULT_ONNX_MODEL)
            if HAVE_ORT and self.ai_segmenter.is_loaded():
                self.depth_map = self.ai_segmenter.predict_alpha_mask(layer.image)
            else:
                self.depth_map = estimate_pseudo_depth_map(layer.image)
        th = self.depth_bg_threshold if threshold is None else int(threshold)
        fe = self.depth_feather if feather is None else int(feather)
        self.depth_bg_threshold = th
        self.depth_feather = fe
        layer.image = apply_mask_to_image(layer.image, self.depth_map,
                                          threshold=th, feather=fe)
        self.invalidate()
        self.edited.emit()

    def trigger_inpainting_fill(self):
        if self.sel is None:
            QMessageBox.information(self, APP_NAME, _("Please select an object first to remove and fill."))
            return
        self.begin_edit()
        layer = self.cur_layer()
        layer.image = advanced_inpainting(layer.image, self.sel.rect)
        self.commit_selection()
        self.invalidate()
        self.edited.emit()

    def trigger_content_aware_expand(self, nw, nh):
        self.begin_edit()
        layer = self.cur_layer()
        layer.image = advanced_content_aware_expand(layer.image, nw, nh)
        self.update_size()
        self.sizeChanged.emit()
        self.invalidate()
        self.edited.emit()

    def _ensure_lifted(self):
        if self.sel.image is None:
            self.begin_edit()
            self.lift_selection(True)

    def _point_in_selection(self, ip):
        if self.sel is None:
            return False
        pt = QPoint(int(math.floor(ip.x())), int(math.floor(ip.y())))
        if not self.sel.rect.contains(pt):
            return False
        if self.sel.path is not None and self.sel.image is None:
            local_pt = QPointF(ip.x() - self.sel.rect.x(), ip.y() - self.sel.rect.y())
            return self.sel.path.contains(local_pt)
        return True

    def contextMenuEvent(self, event):
        ip = self.to_img(event.pos())
        if not self._point_in_selection(ip):
            super().contextMenuEvent(event)
            return

        self.drag = None
        self.air_timer.stop()

        menu = QMenu(self)
        act_cut = menu.addAction(ficon("cut", 18), _("Cut"))
        act_copy = menu.addAction(ficon("copy", 18), _("Copy"))
        act_paste = menu.addAction(ficon("paste", 18), _("Paste"))
        act_paste.setEnabled(self.clipboard_has_image())
        act_del = menu.addAction(ficon("trash", 18), _("Delete"))
        menu.addSeparator()

        act_crop = menu.addAction(ficon("crop", 18), _("Crop to selection"))
        act_invert = menu.addAction(_("Invert colors"))
        menu.addSeparator()

        rot_menu = menu.addMenu(ficon("rotate_r", 18), _("Rotate / flip"))
        act_rot_r = rot_menu.addAction(_("Rotate right 90°"))
        act_rot_l = rot_menu.addAction(_("Rotate left 90°"))
        act_rot_180 = rot_menu.addAction(_("Rotate 180°"))
        rot_menu.addSeparator()
        act_flip_h = rot_menu.addAction(_("Flip horizontal"))
        act_flip_v = rot_menu.addAction(_("Flip vertical"))

        menu.addSeparator()
        act_inpaint = menu.addAction(ficon("sparkle", 18), _("Delete & fill selection"))
        act_rm_bg = menu.addAction(ficon("removebg", 18), _("Remove background in selection"))
        menu.addSeparator()
        act_deselect = menu.addAction(_("Deselect"))

        chosen = menu.exec(event.globalPos())
        if chosen is None:
            return
        if chosen == act_cut:
            self.cut_selection()
        elif chosen == act_copy:
            self.copy_selection()
        elif chosen == act_paste:
            img = self.clipboard_image()
            if not img.isNull():
                self.paste_image(img)
        elif chosen == act_del:
            self.delete_selection()
        elif chosen == act_crop:
            self.crop_to_selection()
        elif chosen == act_invert:
            self.invert_selection_colors()
        elif chosen == act_rot_r:
            self.rotate(90)
        elif chosen == act_rot_l:
            self.rotate(-90)
        elif chosen == act_rot_180:
            self.rotate(180)
        elif chosen == act_flip_h:
            self.flip(True)
        elif chosen == act_flip_v:
            self.flip(False)
        elif chosen == act_inpaint:
            self.trigger_inpainting_fill()
        elif chosen == act_rm_bg:
            self.remove_selection_background()
        elif chosen == act_deselect:
            self.commit_selection()

    def rotate(self, angle):
        mode = self._xform_mode(aa=self.anti_aliasing if angle % 90 else True)
        if self.shape_editing():
            s = self.shape
            if s["kind"] == "line":
                c = QPointF((s["p0"].x() + s["p1"].x()) / 2,
                            (s["p0"].y() + s["p1"].y()) / 2)
                s["p0"] = self._rot_pt(s["p0"], c, angle)
                s["p1"] = self._rot_pt(s["p1"], c, angle)
            else:
                s["angle"] = (s.get("angle", 0.0) + angle + 180.0) % 360.0 - 180.0
            self.update()
            return
        if self.sel is not None:
            self._ensure_lifted()
            s = self.sel
            old = s.rect
            img = s.image.transformed(QTransform().rotate(angle), mode).convertToFormat(FMT)
            s.image = img
            if angle % 90 == 0:
                s.rect = QRect(old.topLeft(), img.size())
            else:
                cx = old.x() + old.width() / 2.0
                cy = old.y() + old.height() / 2.0
                s.rect = QRect(int(round(cx - img.width() / 2.0)),
                               int(round(cy - img.height() / 2.0)),
                               img.width(), img.height())
            self.selectionChanged.emit(s.rect.size())
        else:
            self.finish_pending()
            self.commit_selection()
            self.begin_edit()
            for l in self.doc.layers:
                l.image = l.image.transformed(QTransform().rotate(angle), mode).convertToFormat(FMT)
            self.update_size()
            self.sizeChanged.emit()
        self.invalidate()
        self.edited.emit()

    def flip(self, horizontal):
        self.finish_pending()
        if self.sel is not None:
            self._ensure_lifted()
            s = self.sel
            s.image = s.image.mirrored(horizontal, not horizontal)
        else:
            self.commit_selection()
            self.begin_edit()
            for l in self.doc.layers:
                l.image = l.image.mirrored(horizontal, not horizontal)
        self.invalidate()
        self.edited.emit()

    def crop_to_selection(self):
        if self.sel is None:
            return
        rect = QRect(self.sel.rect).intersected(self.img_rect())
        self.commit_selection()
        if rect.isEmpty():
            return
        self.begin_edit()
        for l in self.doc.layers:
            l.image = l.image.copy(rect)
        self.update_size()
        self.sizeChanged.emit()
        self.invalidate()
        self.edited.emit()
        
    def refresh_shape_style(self):
        """Henüz işlenmemiş (düzenleme/çizim aşamasındaki) şeklin renk ve stilini anlık günceller."""
        s = self.shape
        if s is not None:
            # Sağ tıkla çizilmemişse sol tık (color1 / color2) esas alınır
            s["fg"] = QColor(self.color1)
            s["bg"] = QColor(self.color2)
            s["width"] = max(1, int(self.size))
            s["aa"] = self.anti_aliasing
        self.refresh_text_style()
        self.update()

    def resize_canvas(self, w, h, dx=0, dy=0):
        """Tuvali (w, h) yapar; eski içerik (dx, dy) kaydırmasıyla yerleştirilir
        (sol/üstten boyutlandırmada içerik kaymasın diye)."""
        w = max(1, min(int(w), 20000))
        h = max(1, min(int(h), 20000))
        for i, l in enumerate(self.doc.layers):
            new = QImage(w, h, FMT)
            new.fill(self.color2 if i == 0 else TRANSPARENT)
            p = QPainter(new)
            # Source: eski pikselleri alfa dahil aynen kopyalar (arka plan rengiyle karışmaz)
            p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
            p.drawImage(int(dx), int(dy), l.image)
            p.end()
            l.image = new
        self.update_size()
        self.sizeChanged.emit()
        self.invalidate()

    def apply_resize(self, nw, nh, skew_h, skew_v):
        mode = self._xform_mode()

        def xform(img):
            if (nw, nh) != (img.width(), img.height()) and nw > 0 and nh > 0:
                img = img.scaled(nw, nh, Qt.AspectRatioMode.IgnoreAspectRatio, mode)
            if skew_h or skew_v:
                t = QTransform().shear(math.tan(math.radians(skew_h)),
                                       math.tan(math.radians(skew_v)))
                img = img.transformed(t, mode)
            return img.convertToFormat(FMT)

        if self.sel is not None:
            self._ensure_lifted()
            s = self.sel
            s.image = xform(s.image)
            s.rect = QRect(s.rect.topLeft(), s.image.size())
            self.selectionChanged.emit(s.rect.size())
        else:
            self.commit_selection()
            self.begin_edit()
            for i, l in enumerate(self.doc.layers):
                was_opaque = (i == 0) and image_is_opaque(l.image)
                img = xform(l.image)
                if i == 0 and was_opaque:
                    bg = QImage(img.size(), FMT)
                    bg.fill(self.color2)
                    p = QPainter(bg)
                    p.drawImage(0, 0, img)
                    p.end()
                    img = bg
                l.image = img
            self.update_size()
            self.sizeChanged.emit()
        self.invalidate()
        self.edited.emit()

    def _font(self, scale=1.0, aa=None):
        f = QFont(self.tf["family"])
        f.setPixelSize(max(1, int(round(self.tf["size"] * scale))))
        f.setBold(self.tf["bold"])
        f.setItalic(self.tf["italic"])
        f.setUnderline(self.tf["underline"])
        f.setStrikeOut(self.tf["strike"])
        use_aa = self.anti_aliasing if aa is None else bool(aa)
        if not use_aa:
            f.setStyleStrategy(QFont.StyleStrategy.NoAntialias)
        return f

    @staticmethod
    def _css_color(c):
        return "rgba(%d,%d,%d,%d)" % (c.red(), c.green(), c.blue(), c.alpha())

    def _apply_text_css(self, ed=None):
        """Yazı kutusunun renk/zemin görünümünü güncel durumdan (renk, opak) üretir."""
        ed = ed or self.text_edit
        st = self.text_state
        if ed is None or st is None:
            return
        fg, bg = st["fg"], st["bg"]
        bgcss = self._css_color(bg) if self.tf["opaque"] else "transparent"
        ed.setStyleSheet("QPlainTextEdit { background: %s; color: %s; border: none;"
                         " selection-background-color: %s; selection-color: %s; }"
                         % (bgcss, self._css_color(fg), TH.accent, TH.accent_text))
        pal = ed.palette()
        pal.setColor(QPalette.ColorRole.Text, fg)          # imleç (caret) rengi
        ed.setPalette(pal)

    def refresh_text_style(self):
        """Ana/yan renk değişince, yazı yazılırken kutu ve işlenecek renk anında güncellenir."""
        ed, st = self.text_edit, self.text_state
        if ed is None or st is None:
            return
        fg, bg = (self.color2, self.color1) if st.get("right") else (self.color1, self.color2)
        st["fg"], st["bg"] = QColor(fg), QColor(bg)
        self._apply_text_css(ed)
        ed.update()

    def set_text_options(self, **kw):
        self.tf.update(kw)
        if self.text_edit is not None:
            aa = self.text_state.get("aa", self.anti_aliasing) if self.text_state else self.anti_aliasing
            self.text_edit.setFont(self._font(self.zoom, aa=aa))
            self._apply_text_css()
            self._text_resize()

    def start_text(self, ip, fg, bg, right=False):
        pos = QPoint(int(math.floor(ip.x())), int(math.floor(ip.y())))
        aa = self.anti_aliasing
        self.text_state = {"pos": pos, "fg": QColor(fg), "bg": QColor(bg), "aa": aa,
                           "right": bool(right)}
        ed = QPlainTextEdit(self)
        ed.setFrameShape(QFrame.Shape.NoFrame)
        ed.document().setDocumentMargin(0)
        ed.setLineWrapMode(QPlainTextEdit.LineWrapMode.NoWrap)
        ed.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        ed.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self._apply_text_css(ed)
        ed.setFont(self._font(self.zoom, aa=aa))
        ed.textChanged.connect(self._text_resize)
        ed.installEventFilter(self)
        self.text_edit = ed

        grip = _TextDragGrip(self, self)
        self.text_grip = grip

        self._text_resize()
        ed.show()
        grip.show()
        ed.setFocus()

    def _reposition_text(self):
        ed = self.text_edit
        if ed is None:
            return
        aa = self.text_state.get("aa", self.anti_aliasing) if self.text_state else self.anti_aliasing
        ed.setFont(self._font(self.zoom, aa=aa))
        self._text_resize()

    def _text_resize(self):
        ed = self.text_edit
        if ed is None:
            return
        pos = self.text_state["pos"]
        fm = QFontMetrics(ed.font())
        lines = ed.toPlainText().split("\n") or [""]
        w = max(fm.horizontalAdvance(l.replace("\t", "    ")) for l in lines)
        w = max(w, fm.horizontalAdvance("M"))
        h = fm.lineSpacing() * len(lines)
        ex = int(MARGIN + pos.x() * self.zoom)
        ey = int(MARGIN + pos.y() * self.zoom)
        ew = w + 24
        eh = h + 6
        ed.setGeometry(ex, ey, ew, eh)
        ed.raise_()
        if self.text_grip is not None:
            gw = max(28, min(ew, 80))
            gy = max(2, ey - self.text_grip.height() - 2)
            self.text_grip.setGeometry(ex, gy, gw, self.text_grip.height())
            self.text_grip.raise_()
        self.update()

    def eventFilter(self, obj, ev):
        if obj is self.text_edit and ev.type() == QEvent.Type.KeyPress \
                and ev.key() == Qt.Key.Key_Escape:
            self.commit_text()
            return True
        return super().eventFilter(obj, ev)

    def commit_text(self):
        ed = self.text_edit
        grip = self.text_grip
        if ed is None:
            return
        txt = ed.toPlainText()
        st = self.text_state
        self.text_edit = None
        self.text_grip = None
        self.text_state = None
        ed.hide()
        ed.deleteLater()
        if grip is not None:
            grip.hide()
            grip.deleteLater()
        if txt.strip():
            aa = st.get("aa", self.anti_aliasing)
            self.begin_edit()
            p = QPainter(self.cur_layer().image)
            p.setOpacity(self.opacity)
            p.setRenderHint(QPainter.RenderHint.TextAntialiasing, aa)
            p.setRenderHint(QPainter.RenderHint.Antialiasing, aa)
            p.setFont(self._font(1.0, aa=aa))
            flags = Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop
            area = QRectF(st["pos"].x(), st["pos"].y(), 20000, 20000)
            if self.tf["opaque"]:
                br = p.boundingRect(area, flags, txt)
                p.fillRect(br, st["bg"])
            p.setPen(st["fg"])
            p.drawText(area, flags, txt)
            p.end()
        self.invalidate()
        self.edited.emit()

    def _hover_cursor(self, pos):
        if self.warp_enabled and self._warp_handle_hit(pos) is not None:
            self.setCursor(Qt.CursorShape.CrossCursor)
            return
        if self.shape_editing() and self.tool == "shape":
            hit = self._shape_hit(self.shape, self.to_img(QPointF(pos)))
            if hit == "rot":
                self.setCursor(Qt.CursorShape.PointingHandCursor)
                return
            if hit == "body" or hit in ("p0", "p1"):
                self.setCursor(Qt.CursorShape.SizeAllCursor)
                return
            if hit is not None:
                self.setCursor(self._resize_cursor(hit, self.shape.get("angle", 0.0)))
                return
        if self.sel is not None and self.tool in ("select", "free", "smart_select"):
            rkey = self._sel_handle_hit(pos)
            if rkey is not None:
                self.setCursor(self._resize_cursor(rkey, 0.0))
                return
        hp = self._sel_rot_handle()
        if hp is not None and abs(pos.x() - hp[1].x()) <= 9 and abs(pos.y() - hp[1].y()) <= 9:
            self.setCursor(Qt.CursorShape.PointingHandCursor)
            return
        for k, r in self.handle_rects().items():
            if r.adjusted(-3, -3, 3, 3).contains(pos):
                self.setCursor({"r": Qt.CursorShape.SizeHorCursor,
                                "l": Qt.CursorShape.SizeHorCursor,
                                "b": Qt.CursorShape.SizeVerCursor,
                                "t": Qt.CursorShape.SizeVerCursor,
                                "br": Qt.CursorShape.SizeFDiagCursor,
                                "tl": Qt.CursorShape.SizeFDiagCursor,
                                "tr": Qt.CursorShape.SizeBDiagCursor,
                                "bl": Qt.CursorShape.SizeBDiagCursor}[k])
                return
        if self.sel is not None and self.tool in ("select", "free", "smart_select"):
            ip = self.to_img(QPointF(pos))
            if self.sel.rect.contains(QPoint(int(math.floor(ip.x())),
                                              int(math.floor(ip.y())))):
                self.setCursor(Qt.CursorShape.SizeAllCursor)
                return
        self.setCursor(self.tool_cursor)

    def mousePressEvent(self, e):
        self.setFocus()
        if e.button() not in (Qt.MouseButton.LeftButton, Qt.MouseButton.RightButton):
            return
        pos = e.position()
        right = e.button() == Qt.MouseButton.RightButton
        fg, bg = (self.color2, self.color1) if right else (self.color1, self.color2)
        if self.warp_enabled and not right:
            widx = self._warp_handle_hit(pos.toPoint())
            if widx is not None and self._warp_materialize():
                self.drag = {"type": "warp_pt", "idx": widx}
                self.update()
                return
        self.commit_text()
        for key, r in self.handle_rects().items():
            if r.adjusted(-3, -3, 3, 3).contains(pos.toPoint()):
                self.finish_pending()
                self.commit_selection()
                self.drag = {"type": "canvas", "key": key, "size": None, "rect": None}
                return
        ip = self.to_img(pos)
        if right and self._point_in_selection(ip):
            return
        t = self.tool
        ix, iy = int(math.floor(ip.x())), int(math.floor(ip.y()))
        if t not in ("select", "free", "smart_select") and self.sel is not None:
            self.commit_selection()
        if t in ("select", "free", "smart_select") and self.sel is not None:
            rkey = self._sel_handle_hit(pos.toPoint())
            if rkey is not None:
                self._ensure_lifted()
                s = self.sel
                tp = self._sel_handle_points().get(rkey)
                off = QPointF(tp.x() - ip.x(), tp.y() - ip.y()) if tp is not None else QPointF(0, 0)
                self.drag = {"type": "sel_resize", "key": rkey, "off": off,
                             "base": s.image.copy(), "orig_rect": QRectF(s.rect)}
                return
            hp = self._sel_rot_handle()
            if hp is not None and abs(pos.x() - hp[1].x()) <= 9 \
                    and abs(pos.y() - hp[1].y()) <= 9:
                self._ensure_lifted()
                s = self.sel
                c = QPointF(s.rect.x() + s.rect.width() / 2.0,
                            s.rect.y() + s.rect.height() / 2.0)
                self.drag = {"type": "sel_rot", "base": s.image.copy(), "c": c,
                             "a0": math.degrees(math.atan2(ip.y() - c.y(), ip.x() - c.x()))}
                return
        if t == "smart_select":
            self.trigger_smart_object_select(ip)
            return
        if t in ("select", "free"):
            if self.sel is not None and self.sel.rect.contains(QPoint(ix, iy)):
                self.drag = {"type": "move", "off": QPoint(ix, iy) - self.sel.rect.topLeft(),
                             "started": False,
                             "copy": bool(e.modifiers() & Qt.KeyboardModifier.ControlModifier)}
            else:
                self.commit_selection()
                self.drag = {"type": "select", "start": ip, "cur": ip,
                             "free": t == "free", "path": QPainterPath(ip), "pts": [ip]}
            return
        inside = 0 <= ix < self.doc.width and 0 <= iy < self.doc.height
        if t in ("pencil", "brush", "eraser"):
            self.begin_stroke(ip, fg, bg)
        elif t == "fill":
            if inside:
                self.begin_edit()
                flood_fill(self.cur_layer().image, ix, iy, fg)
                self.invalidate()
                self.edited.emit()
        elif t == "picker":
            if inside:
                self.colorPicked.emit(self.composite().pixelColor(ix, iy), right)
        elif t == "magnifier":
            self.zoom_steps(-1 if right else 1, pos)
        elif t == "text":
            self.start_text(ip, fg, bg, right)
        elif t == "shape":
            self._press_shape(ip, fg, bg)

    def _press_shape(self, ip, fg, bg):
        k = self.shape_kind
        c = self.pc(ip)
        s = self.shape
        if s is not None and s.get("editing"):
            if self._begin_shape_edit_drag(ip):
                return
            self.commit_shape()
            s = None
        aa = self.anti_aliasing
        if k == "polygon":
            if s is None or s["kind"] != "polygon":
                self.finish_pending()
                self.shape = {"kind": k, "pts": [c], "cur": c, "fg": fg, "bg": bg, "aa": aa}
            else:
                pts = s["pts"]
                if len(pts) >= 3 and math.hypot(c.x() - pts[0].x(),
                                                c.y() - pts[0].y()) * self.zoom < 8:
                    self.commit_shape()
                else:
                    pts.append(c)
            self.update()
            return
        if k == "curve" and s is not None and s["kind"] == "curve" and s["stage"] >= 1:
            self.drag = {"type": "curve"}
            return
        self.finish_pending()
        self.shape = {"kind": k, "p0": c, "p1": c, "fg": fg, "bg": bg, "stage": 0, "aa": aa}
        self.drag = {"type": "shape"}

    def mouseDoubleClickEvent(self, e):
        if self.shape is not None and self.shape["kind"] == "polygon":
            self.commit_shape()
        else:
            self.mousePressEvent(e)

    def mouseMoveEvent(self, e):
        pos = e.position()
        ip = self.to_img(pos)
        W, H = self.doc.width, self.doc.height
        ix, iy = int(math.floor(ip.x())), int(math.floor(ip.y()))
        if 0 <= ix < W and 0 <= iy < H:
            self.cursorMoved.emit(ix, iy)
        else:
            self.cursorMoved.emit(-1, -1)
        d = self.drag
        if d is None:
            self._hover_cursor(pos.toPoint())
            if self.shape is not None and self.shape["kind"] == "polygon":
                self.shape["cur"] = self.pc(ip)
                self.update()
            return
        t = d["type"]
        shift = bool(e.modifiers() & Qt.KeyboardModifier.ShiftModifier)
        if t == "stroke":
            self.stroke_to(d["last"], ip)
            d["last"] = ip
        elif t == "canvas":
            key = d["key"]
            x0, y0, x1, y1 = 0, 0, W, H
            if "l" in key:
                x0 = min(int(round(ip.x())), W - 1)
            if "r" in key:
                x1 = max(int(round(ip.x())), 1)
            if "t" in key:
                y0 = min(int(round(ip.y())), H - 1)
            if "b" in key:
                y1 = max(int(round(ip.y())), 1)
            x1, y1 = max(x1, x0 + 1), max(y1, y0 + 1)
            d["rect"] = (x0, y0, x1, y1)
            d["size"] = (x1 - x0, y1 - y0)
            QToolTip.showText(e.globalPosition().toPoint(),
                              "%d \u00d7 %d px" % d["size"], self)
            self.sizeChanged.emit()
            self.update()
        elif t == "select":
            d["cur"] = ip
            if d["free"]:
                d["path"].lineTo(ip)
                d["pts"].append(ip)
                self.rubber = QPainterPath(d["path"])
                self.selectionChanged.emit(self.rubber.boundingRect().size().toSize())
            else:
                a = d["start"]
                x0, x1 = sorted((round(a.x()), round(ip.x())))
                y0, y1 = sorted((round(a.y()), round(ip.y())))
                self.rubber = QRectF(x0, y0, x1 - x0, y1 - y0)
                self.selectionChanged.emit(QSize(x1 - x0, y1 - y0))
            self.update()
        elif t == "move":
            if not d["started"]:
                self.begin_edit()
                self.lift_selection(clear=not d["copy"])
                d["started"] = True
            self.sel.rect.moveTopLeft(QPoint(ix, iy) - d["off"])
            self.update()
        elif t == "shape":
            s = self.shape
            s["p1"] = self.pc(self._constrain(s["p0"], ip, s["kind"], shift))
            self.update()
        elif t == "curve":
            s = self.shape
            c = self.pc(ip)
            if s["stage"] == 1:
                s["c1"] = c
            else:
                s["c2"] = c
            self.update()
        elif t == "shape_move":
            s = self.shape
            dx, dy = ip.x() - d["start"].x(), ip.y() - d["start"].y()
            s["p0"] = QPointF(d["p0"].x() + dx, d["p0"].y() + dy)
            s["p1"] = QPointF(d["p1"].x() + dx, d["p1"].y() + dy)
            self.update()
        elif t == "shape_resize":
            self._shape_resize_to(d, ip, shift)
            self.update()
        elif t == "shape_pt":
            s = self.shape
            other = s["p1"] if d["key"] == "p0" else s["p0"]
            off = d.get("off")
            tip = QPointF(ip.x() + off.x(), ip.y() + off.y()) if off is not None else ip
            s[d["key"]] = self.pc(self._constrain(other, tip, "line", shift))
            self.update()
        elif t == "shape_rot":
            s = self.shape
            c = d["c"]
            delta = math.degrees(math.atan2(ip.y() - c.y(), ip.x() - c.x())) - d["a0"]
            if s["kind"] == "line":
                if shift:
                    delta = round(delta / 15.0) * 15.0
                s["p0"] = self._rot_pt(d["p0"], c, delta)
                s["p1"] = self._rot_pt(d["p1"], c, delta)
            else:
                ang = d["angle"] + delta
                if shift:
                    ang = round(ang / 15.0) * 15.0
                s["angle"] = (ang + 180.0) % 360.0 - 180.0
            self.update()
        elif t == "warp_pt":
            self._warp_drag_to(d["idx"], ip)
            self.update()
        elif t == "sel_resize":
            self._sel_resize_to(d, ip, shift)
            self.update()
        elif t == "sel_rot":
            s = self.sel
            c = d["c"]
            delta = math.degrees(math.atan2(ip.y() - c.y(), ip.x() - c.x())) - d["a0"]
            if shift:
                delta = round(delta / 15.0) * 15.0
            img = d["base"].transformed(
                QTransform().rotate(delta),
                self._xform_mode(aa=True)).convertToFormat(FMT)
            s.image = img
            s.rect = QRect(int(round(c.x() - img.width() / 2.0)),
                           int(round(c.y() - img.height() / 2.0)),
                           img.width(), img.height())
            self.selectionChanged.emit(s.rect.size())
            self.update()

    def mouseReleaseEvent(self, e):
        d = self.drag
        if not d:
            return
        t = d["type"]
        self.drag = None
        if t == "stroke":
            self.drag = d
            self.end_stroke()
            self.drag = None
        elif t == "warp_pt":
            self._warp_timer.stop()
            if self.warp_quad:
                self.warp_quad["dirty"] = False
            self._warp_render(aa=self.anti_aliasing)
            self.invalidate()
            self.edited.emit()
        elif t == "canvas":
            rc = d.get("rect")
            if rc and rc != (0, 0, self.doc.width, self.doc.height):
                x0, y0, x1, y1 = rc
                self.begin_edit()
                self.resize_canvas(x1 - x0, y1 - y0, -x0, -y0)
                self.edited.emit()
            QToolTip.hideText()
        elif t == "select":
            self.drag = d
            self._finish_select()
            self.drag = None
        elif t == "shape":
            s = self.shape
            if s["p0"] == s["p1"]:
                self.shape = None
            elif s["kind"] == "curve":
                s["stage"] = 1
            else:
                s["editing"] = True
                s["angle"] = 0.0
        elif t == "curve":
            s = self.shape
            if s["stage"] == 1:
                s["stage"] = 2
                s["c2"] = s.get("c1", s["p1"])
            else:
                self.commit_shape()
        self.update()

    def wheelEvent(self, e):
        if e.modifiers() & Qt.KeyboardModifier.ControlModifier:
            dy = e.angleDelta().y()
            if dy:
                self.zoom_steps(1 if dy > 0 else -1, e.position())
            e.accept()
        else:
            e.ignore()

    def keyPressEvent(self, e):
        k = e.key()
        if k in (Qt.Key.Key_Return, Qt.Key.Key_Enter):
            self.finish_pending()
        elif k == Qt.Key.Key_Escape:
            if self.shape is not None:
                self.shape = None
                self.drag = None
            else:
                self.commit_selection()
            self.update()
        elif self.shape_editing() and k in (Qt.Key.Key_Left, Qt.Key.Key_Right,
                                            Qt.Key.Key_Up, Qt.Key.Key_Down):
            dx = {Qt.Key.Key_Left: -1, Qt.Key.Key_Right: 1}.get(k, 0)
            dy = {Qt.Key.Key_Up: -1, Qt.Key.Key_Down: 1}.get(k, 0)
            s = self.shape
            s["p0"] = QPointF(s["p0"].x() + dx, s["p0"].y() + dy)
            s["p1"] = QPointF(s["p1"].x() + dx, s["p1"].y() + dy)
            self.update()
        elif self.sel is not None and k in (Qt.Key.Key_Left, Qt.Key.Key_Right,
                                            Qt.Key.Key_Up, Qt.Key.Key_Down):
            dx = {Qt.Key.Key_Left: -1, Qt.Key.Key_Right: 1}.get(k, 0)
            dy = {Qt.Key.Key_Up: -1, Qt.Key.Key_Down: 1}.get(k, 0)
            if self.sel.image is None:
                self.begin_edit()
                self.lift_selection(True)
            self.sel.rect.translate(dx, dy)
            self.update()
        else:
            super().keyPressEvent(e)



# --------------------------------------------------------------------------
# 5. Diyaloglar ve gömülü paneller
# --------------------------------------------------------------------------
def _vsep():
    s = QFrame()
    s.setObjectName("sep")
    s.setFrameShape(QFrame.Shape.NoFrame)
    s.setFixedWidth(1)
    return s


def _label(text, role=None):
    l = QLabel(text)
    if role:
        l.setProperty("role", role)
    return l


class ResizeDialog(QDialog):
    def __init__(self, w, h, selection=False, parent=None):
        super().__init__(parent)
        self.setWindowTitle(_("Resize and skew"))
        self.w, self.h = w, h
        lay = QVBoxLayout(self)
        self.rb_pct = QRadioButton(_("Percentage"))
        self.rb_px = QRadioButton(_("Pixels"))
        self.rb_pct.setChecked(True)
        row = QHBoxLayout()
        row.addWidget(self.rb_pct)
        row.addWidget(self.rb_px)
        lay.addLayout(row)
        form = QFormLayout()
        self.sx = QSpinBox()
        self.sy = QSpinBox()
        for s in (self.sx, self.sy):
            s.setRange(1, 20000)
            s.setValue(100)
        self.keep = QCheckBox(_("Maintain aspect ratio"))
        self.keep.setChecked(True)
        self.kh = QSpinBox()
        self.kv = QSpinBox()
        for s in (self.kh, self.kv):
            s.setRange(-89, 89)
            s.setSuffix("°")
        form.addRow(_("Horizontal:"), self.sx)
        form.addRow(_("Vertical:"), self.sy)
        form.addRow("", self.keep)
        form.addRow(_("Skew horizontal:"), self.kh)
        form.addRow(_("Skew vertical:"), self.kv)
        lay.addLayout(form)
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok |
                              QDialogButtonBox.StandardButton.Cancel)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)
        self.rb_px.toggled.connect(self._mode)
        self.sx.valueChanged.connect(lambda v: self._link(self.sx, self.sy, w, h))
        self.sy.valueChanged.connect(lambda v: self._link(self.sy, self.sx, h, w))

    def _mode(self, px):
        for s, base in ((self.sx, self.w), (self.sy, self.h)):
            s.blockSignals(True)
            s.setValue(base if px else 100)
            s.blockSignals(False)

    def _link(self, src, dst, sbase, dbase):
        if not self.keep.isChecked():
            return
        dst.blockSignals(True)
        if self.rb_px.isChecked():
            dst.setValue(max(1, round(src.value() * dbase / max(1, sbase))))
        else:
            dst.setValue(src.value())
        dst.blockSignals(False)

    def result_values(self):
        if self.rb_px.isChecked():
            nw, nh = self.sx.value(), self.sy.value()
        else:
            nw = max(1, round(self.w * self.sx.value() / 100))
            nh = max(1, round(self.h * self.sy.value() / 100))
        return nw, nh, self.kh.value(), self.kv.value()


class PropertiesDialog(QDialog):
    def __init__(self, doc, parent=None):
        super().__init__(parent)
        self.setWindowTitle(_("Image properties"))
        lay = QVBoxLayout(self)
        form = QFormLayout()
        self.w = QSpinBox()
        self.h = QSpinBox()
        for s, v in ((self.w, doc.width), (self.h, doc.height)):
            s.setRange(1, 20000)
            s.setValue(v)
            s.setSuffix(" px")
        form.addRow(_("File:"), QLabel(doc.path or _("(not saved)")))
        form.addRow(_("Layers:"), QLabel(str(len(doc.layers))))
        form.addRow(_("Width:"), self.w)
        form.addRow(_("Height:"), self.h)
        lay.addLayout(form)
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok |
                              QDialogButtonBox.StandardButton.Cancel)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)


class _BgMaskWorker(QThread):
    finished_mask = Signal(object)
    failed_mask = Signal(str)

    def __init__(self, segmenter, qimg, size_px, invert, parent=None):
        super().__init__(parent)
        self.segmenter = segmenter
        self.qimg = qimg
        self.size_px = size_px
        self.invert = invert

    def run(self):
        try:
            mask = self.segmenter.predict_alpha_mask(
                self.qimg, fallback_size=self.size_px, invert=self.invert)
            self.finished_mask.emit(mask)
        except Exception as exc:
            self.failed_mask.emit(str(exc))


class Swatch(QWidget):
    pressed = Signal(object)

    def __init__(self, color=None, d=18, parent=None):
        super().__init__(parent)
        self.color = QColor(color) if color else None
        self.d = d
        self.active = False
        self.setFixedSize(d + 6, d + 6)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def set_color(self, c):
        self.color = QColor(c) if c else None
        self.update()

    def set_active(self, a):
        self.active = a
        self.update()

    def mousePressEvent(self, e):
        self.pressed.emit(e.button())

    def paintEvent(self, _ev):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = QRectF(3, 3, self.d, self.d)
        if self.color is not None:
            if self.color.alpha() < 255:      # yarı saydam renk: dama arka planı
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("#ffffff"))
                p.drawEllipse(r)
                p.setBrush(QColor("#cfcfcf"))
                p.drawPie(r, 90 * 16, 90 * 16)
                p.drawPie(r, 270 * 16, 90 * 16)
            p.setBrush(self.color)
            p.setPen(QPen(QColor(TH.border_strong), 1))
        else:
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(TH.border_strong), 1, Qt.PenStyle.DotLine))
        p.drawEllipse(r)
        if self.active:
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(TH.accent), 2))
            p.drawEllipse(r.adjusted(-2, -2, 2, 2))
        p.end()


class FloatingPanel(QFrame):
    """Tuvalin üstünde süzülen WinUI 'flyout' kartı (yer kaplamaz)."""

    def __init__(self, parent=None, shadow=True):
        super().__init__(parent)
        self.setObjectName("flyout")
        self.collapsed = False
        self.transparent_bg = False
        if shadow:
            eff = QGraphicsDropShadowEffect(self)
            eff.setBlurRadius(26)
            eff.setOffset(0, 4)
            eff.setColor(getattr(TH, "shadow", QColor(0, 0, 0, 90)))
            self.setGraphicsEffect(eff)

    def set_transparent(self, on):
        self.transparent_bg = bool(on)
        self.setStyleSheet("QFrame#flyout { background: transparent; border: none; }"
                           if on else "")
        eff = self.graphicsEffect()
        if eff is not None:
            eff.setEnabled(not on)


class RibbonScroll(QScrollArea):
    """Dar pencerede yatay kayan şerit; tekerlek yatay kaydırır."""

    def wheelEvent(self, e):
        bar = self.horizontalScrollBar()
        if bar.maximum() > 0:
            d = e.angleDelta().y() or e.angleDelta().x()
            bar.setValue(bar.value() - d)
            e.accept()
        else:
            e.ignore()


class CanvasHost(QWidget):
    """Kaydırma alanını taşır; yüzen panelleri tuvalin kenarlarına yerleştirir."""

    MARGIN = 10

    def __init__(self, scroll, parent=None):
        super().__init__(parent)
        self.setObjectName("hostbg")
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        self.scroll = scroll
        self.size_panel = None      # boyut/opaklık
        self.layers_panel = None    # katmanlar
        self.flyout = None          # ayarlar / AI maske (tek seferde biri)
        self.size_side = "left"
        self.layers_side = "right"
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.addWidget(scroll)

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self.relayout()

    def relayout(self):
        m = self.MARGIN
        sc = self.scroll
        rtl = self.layoutDirection() == Qt.LayoutDirection.RightToLeft
        sbw = max(0, sc.width() - sc.viewport().width())
        bm = m + max(0, sc.height() - sc.viewport().height())
        avail_h = max(90, self.height() - m - bm)
        lw = self.width()

        def place(panel, w, h, side):
            # side: "left"/"right" fiziksel kenar; sağ kenarda dikey kaydırma çubuğu payı bırak
            if side == "left":
                x = m
            else:
                x = max(m, lw - w - m - sbw)
            panel.setGeometry(x, m, w, h)
            panel.raise_()
            return x

        left_used = right_used = 0
        if self.size_panel is not None:
            p = self.size_panel
            sz = p.sizeHint() if p.collapsed else QSize(216, min(avail_h, p.sizeHint().height() + 6))
            x = place(p, sz.width(), sz.height(), self.size_side)
            if self.size_side == "left":
                left_used = x + sz.width()
            else:
                right_used = lw - x
        if self.layers_panel is not None and self.layers_panel.isVisible():
            p = self.layers_panel
            w, h = 244, min(avail_h, 420)
            side = self.layers_side
            x = place(p, w, h, side)
            if side == "left":
                left_used = max(left_used, x + w)
            else:
                right_used = max(right_used, lw - x)
        if self.flyout is not None and self.flyout.isVisible():
            f = self.flyout
            w = min(392, max(280, lw - 2 * m))
            h = avail_h
            side = self.layers_side if (self.layers_panel is not None and
                                        self.layers_panel.isVisible()) else "right"
            gap = 10
            if side == "right":
                x = max(m, lw - right_used - (gap if right_used else 0) - w - (0 if right_used else m + sbw))
            else:
                x = left_used + gap
            f.setGeometry(max(m, x), m, w, h)
            f.raise_()


# --------------------------------------------------------------------------
# 5b. Gömülü AI maske / arka plan kaldırma paneli (ayrı pencere AÇMAZ)
# --------------------------------------------------------------------------
class DepthMapPanel(FloatingPanel):
    """U²-Netp / MODNet ONNX maskeleme, 2D Depth Map ve Arka Plan Kaldırma.
    Ana pencerenin içinde yüzen bir kart olarak çalışır; ağır iş ayrı iş parçacığında."""

    def __init__(self, main_win):
        super().__init__(main_win.host)
        self.main_win = main_win
        self.canvas = main_win.canvas
        self.setMinimumWidth(300)
        self._worker = None
        self._bg_worker = None
        self._remove_after_mask = False

        if HAVE_ORT and not self.canvas.ai_segmenter.is_loaded():
            self.canvas.ai_segmenter.try_autoload(DEFAULT_ONNX_MODEL)

        outer = QVBoxLayout(self)
        outer.setContentsMargins(12, 10, 12, 12)
        outer.setSpacing(8)
        head = QHBoxLayout()
        head.addWidget(_label(_("AI mask & background removal"), "title"), 1)
        close = QToolButton()
        close.setIcon(ficon("close", 16))
        close.setToolTip(_("Close"))
        close.clicked.connect(self.hide_panel)
        head.addWidget(close)
        outer.addLayout(head)

        sc = QScrollArea()
        sc.setWidgetResizable(True)
        sc.setFrameShape(QFrame.Shape.NoFrame)
        sc.viewport().setAutoFillBackground(False)
        body = QWidget()
        body.setObjectName("flyoutbody")
        lay = QVBoxLayout(body)
        lay.setContentsMargins(0, 0, 4, 0)
        lay.setSpacing(8)
        sc.setWidget(body)
        outer.addWidget(sc, 1)

        ort_status = _("ONNX Runtime: ready") if HAVE_ORT else _("ONNX Runtime: not installed (classic mode)")
        hint = _label(_("White (255) = keep foreground, dark (0) = remove background.") + "\n" + ort_status, "hint")
        hint.setWordWrap(True)
        lay.addWidget(hint)

        self.preview_lbl = QLabel(_("No mask / depth map yet"))
        self.preview_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.preview_lbl.setMinimumHeight(120)
        self.preview_lbl.setObjectName("card")
        lay.addWidget(self.preview_lbl)

        seg = self.canvas.ai_segmenter
        model_text = (os.path.basename(seg.model_path) if seg.model_path else
                      _("model.onnx (not found)") if not os.path.exists(DEFAULT_ONNX_MODEL)
                      else "model.onnx")
        mrow = QHBoxLayout()
        self.lbl_model = QLabel(model_text)
        self.lbl_model.setProperty("role", "hint")
        self.btn_load_onnx = QPushButton(_("Choose ONNX model…"))
        mrow.addWidget(self.lbl_model, 1)
        mrow.addWidget(self.btn_load_onnx)
        lay.addLayout(mrow)

        form = QFormLayout()
        form.setLabelAlignment(Qt.AlignmentFlag.AlignLeft)
        self.combo_res = QComboBox()
        self.combo_res.addItems([_("256 px (fast)"), _("320 px (balanced)"), _("384 px (detailed)")])
        self.combo_res.setCurrentIndex(1)
        self._res_vals = [256, 320, 384]
        self.combo_norm = QComboBox()
        self.combo_norm.addItems(["imagenet", "0_1", "neg1_1"])
        i = self.combo_norm.findText(seg.norm_mode)
        if i >= 0:
            self.combo_norm.setCurrentIndex(i)
        self.chk_invert = QCheckBox(_("Invert"))
        form.addRow(_("Input size:"), self.combo_res)
        form.addRow(_("Normalization:"), self.combo_norm)
        form.addRow("", self.chk_invert)

        self.bg_thresh_slider = QSlider(Qt.Orientation.Horizontal)
        self.bg_thresh_slider.setRange(0, 255)
        self.bg_thresh_slider.setValue(int(self.canvas.depth_bg_threshold))
        self.bg_thresh_lbl = QLabel(str(self.bg_thresh_slider.value()))
        self.bg_thresh_lbl.setMinimumWidth(34)
        t_row = QHBoxLayout()
        t_row.addWidget(self.bg_thresh_slider, 1)
        t_row.addWidget(self.bg_thresh_lbl)
        form.addRow(_("Mask threshold:"), t_row)
        self.feather_slider = QSlider(Qt.Orientation.Horizontal)
        self.feather_slider.setRange(0, 30)
        self.feather_slider.setValue(int(self.canvas.depth_feather))
        self.feather_lbl = QLabel("%d px" % self.feather_slider.value())
        self.feather_lbl.setMinimumWidth(34)
        f_row = QHBoxLayout()
        f_row.addWidget(self.feather_slider, 1)
        f_row.addWidget(self.feather_lbl)
        form.addRow(_("Edge softness:"), f_row)
        lay.addLayout(form)

        grid = QGridLayout()
        self.btn_ai_mask = QPushButton(_("Generate AI mask"))
        self.btn_load = QPushButton(_("Load mask/depth…"))
        self.btn_gen = QPushButton(_("Classic map"))
        self.btn_layer_copy = QPushButton(_("Make layer"))
        grid.addWidget(self.btn_ai_mask, 0, 0)
        grid.addWidget(self.btn_load, 0, 1)
        grid.addWidget(self.btn_gen, 1, 0)
        grid.addWidget(self.btn_layer_copy, 1, 1)
        lay.addLayout(grid)

        self.progress_bar = QProgressBar()
        self.progress_bar.setRange(0, 100)
        self.progress_bar.setValue(0)
        self.progress_bar.setFormat(_("Ready") + " — %p%")
        self.progress_bar.setTextVisible(True)
        lay.addWidget(self.progress_bar)

        self.btn_rm_bg = QPushButton(_("Remove background"))
        self.btn_rm_bg.setProperty("accent", True)
        lay.addWidget(self.btn_rm_bg)
        lay.addStretch(1)

        self.btn_load_onnx.clicked.connect(self._load_onnx_model)
        self.combo_norm.currentTextChanged.connect(self._on_norm_changed)
        self.btn_ai_mask.clicked.connect(lambda: self._run_ai_mask(remove_after=False))
        self.btn_load.clicked.connect(self._load_depth_file)
        self.btn_gen.clicked.connect(self._generate_pseudo_depth)
        self.btn_layer_copy.clicked.connect(self._add_depth_layer)
        self.bg_thresh_slider.valueChanged.connect(self._on_thresh_changed)
        self.feather_slider.valueChanged.connect(self._on_feather_changed)
        self.btn_rm_bg.clicked.connect(self._remove_bg_now)

        if self.canvas.depth_map is not None:
            self._refresh_preview(self.canvas.depth_map)

    def busy(self):
        return any(w is not None and w.isRunning() for w in (self._worker, self._bg_worker))

    def hide_panel(self):
        self.main_win.close_flyout()

    def _refresh_preview(self, qimg):
        if qimg is None or qimg.isNull():
            self.preview_lbl.setText(_("No mask / depth map yet"))
            return
        pm = QPixmap.fromImage(qimg).scaled(
            340, 130, Qt.AspectRatioMode.KeepAspectRatio,
            Qt.TransformationMode.SmoothTransformation)
        self.preview_lbl.setPixmap(pm)

    def _load_onnx_model(self):
        if not HAVE_ORT:
            QMessageBox.information(
                self, APP_NAME,
                _("To run an ONNX model you need the 'numpy' and 'onnxruntime' packages.") +
                "\n" + "pip install numpy onnxruntime")
            return
        start_dir = DEFAULT_ONNX_MODEL if os.path.exists(DEFAULT_ONNX_MODEL) else _BASE_DIR
        path, _f = QFileDialog.getOpenFileName(
            self, _("Choose U²-Netp or MODNet ONNX model"), start_dir,
            "ONNX (*.onnx);;" + _("All files") + " (*)")
        if not path:
            return
        try:
            self.canvas.ai_segmenter.load_model(path, self.combo_norm.currentText())
            self.lbl_model.setText(os.path.basename(path))
        except Exception as exc:
            QMessageBox.warning(self, APP_NAME, _("Could not load the ONNX model:") + "\n%s" % exc)

    def _on_norm_changed(self, text):
        self.canvas.ai_segmenter.norm_mode = text

    def _set_busy(self, busy):
        for w in (self.btn_load_onnx, self.btn_ai_mask, self.btn_load,
                  self.btn_gen, self.btn_layer_copy, self.btn_rm_bg):
            w.setEnabled(not busy)

    def _ensure_model(self):
        seg = self.canvas.ai_segmenter
        if seg.is_loaded():
            return True
        seg.try_autoload(DEFAULT_ONNX_MODEL)
        if seg.is_loaded():
            self.lbl_model.setText(os.path.basename(seg.model_path))
            return True
        self._load_onnx_model()
        return seg.is_loaded()

    def _run_ai_mask(self, remove_after=False):
        if not self._ensure_model():
            return
        if self.busy():
            return
        self._remove_after_mask = bool(remove_after)
        size_px = self._res_vals[self.combo_res.currentIndex()]
        invert = self.chk_invert.isChecked()
        img_copy = self.canvas.cur_layer().image.copy()
        self._set_busy(True)
        self.progress_bar.setValue(25)
        self.progress_bar.setFormat(_("Generating AI mask...") + " %p%")
        self.preview_lbl.setText(_("Generating AI mask..."))
        self._worker = _BgMaskWorker(self.canvas.ai_segmenter, img_copy, size_px, invert, self)
        self._worker.finished_mask.connect(self._on_ai_mask_done)
        self._worker.failed_mask.connect(self._on_ai_mask_fail)
        self._worker.finished.connect(lambda: self._set_busy(False))
        self._worker.start()

    def _on_ai_mask_done(self, mask_qimg):
        self.canvas.set_depth_map(mask_qimg)
        self._refresh_preview(mask_qimg)
        self.progress_bar.setValue(100)
        self.progress_bar.setFormat(_("Mask ready") + " — %p%")
        if self._remove_after_mask:
            self._remove_after_mask = False
            self._remove_bg_now()

    def _on_ai_mask_fail(self, err):
        self._remove_after_mask = False
        self.progress_bar.setValue(0)
        self.progress_bar.setFormat(_("Error") + " — %p%")
        self.preview_lbl.setText(_("Mask generation failed"))
        QMessageBox.warning(self, APP_NAME, _("Error while generating the AI mask:") + "\n%s" % err)

    def _load_depth_file(self):
        path, _f = QFileDialog.getOpenFileName(
            self, _("Choose mask / depth map"), "", self.main_win._open_filter())
        if not path:
            return
        img = QImage(path)
        if img.isNull():
            QMessageBox.warning(self, APP_NAME, _("Could not open this image."))
            return
        gray = img.convertToFormat(QImage.Format.Format_Grayscale8)
        self.canvas.set_depth_map(gray)
        self._refresh_preview(gray)
        self.progress_bar.setValue(100)
        self.progress_bar.setFormat(_("Mask loaded") + " — %p%")

    def _generate_pseudo_depth(self):
        gray = estimate_pseudo_depth_map(self.canvas.cur_layer().image)
        self.canvas.set_depth_map(gray)
        self._refresh_preview(gray)
        self.progress_bar.setValue(100)
        self.progress_bar.setFormat(_("Classic map ready") + " — %p%")

    def _remove_bg_now(self):
        if self.busy():
            return
        cv = self.canvas
        layer_img = cv.cur_layer().image
        # Maske başka boyuttaki bir görüntüden kalmışsa (eski belge/katman) kullanma
        if cv.depth_map is not None and cv.depth_map.size() != layer_img.size():
            cv.depth_map = None
        if cv.depth_map is None and HAVE_ORT and not cv.ai_segmenter.is_loaded():
            cv.ai_segmenter.try_autoload(DEFAULT_ONNX_MODEL)
            if cv.ai_segmenter.is_loaded():
                self.lbl_model.setText(os.path.basename(cv.ai_segmenter.model_path))
        use_ai = cv.depth_map is None and HAVE_ORT and cv.ai_segmenter.is_loaded()
        img_copy = layer_img.copy()
        mask_copy = cv.depth_map.copy() if cv.depth_map is not None else None
        self._target_doc = cv.doc
        self._target_layer = cv.doc.current
        self._set_busy(True)
        self.progress_bar.setValue(5)
        self.progress_bar.setFormat(_("Starting...") + " %p%")
        self._bg_worker = _RemoveBgWorker(
            qimg=img_copy, segmenter=cv.ai_segmenter if use_ai else None, use_ai=use_ai,
            size_px=self._res_vals[self.combo_res.currentIndex()],
            invert=self.chk_invert.isChecked(), existing_mask=mask_copy,
            threshold=self.bg_thresh_slider.value(), feather=self.feather_slider.value(),
            parent=self)
        self._bg_worker.progress.connect(self._on_bg_progress)
        self._bg_worker.finished_bg.connect(self._on_bg_finished)
        self._bg_worker.failed_bg.connect(self._on_bg_failed)
        self._bg_worker.finished.connect(lambda: self._set_busy(False))
        self._bg_worker.start()

    def _on_bg_progress(self, val, text):
        self.progress_bar.setValue(int(val))
        self.progress_bar.setFormat("%s — %%p%%" % _(text))

    def _on_bg_finished(self, used_mask, result_qimg):
        if used_mask is not None and not used_mask.isNull():
            self._refresh_preview(used_mask)
        # İş sürerken belge değiştiyse sonucu yanlış belgeye uygulama
        if self.canvas.doc is not getattr(self, "_target_doc", None) or \
                self.canvas.doc.current != getattr(self, "_target_layer", -1):
            self.progress_bar.setFormat(_("Cancelled (document changed)") + " — %p%")
            return
        self.canvas.apply_background_removal_result(
            result_qimg=result_qimg, mask_qimg=used_mask,
            threshold=self.bg_thresh_slider.value(), feather=self.feather_slider.value())
        self.progress_bar.setValue(100)
        self.progress_bar.setFormat(_("Done") + " — %p%")

    def _on_bg_failed(self, err):
        self.progress_bar.setValue(0)
        self.progress_bar.setFormat(_("Error") + " — %p%")
        QMessageBox.warning(self, APP_NAME, _("Error while removing the background:") + "\n%s" % err)

    def _add_depth_layer(self):
        if self.canvas.depth_map is None:
            return
        self.main_win._prep_layer_edit()
        d = self.canvas.doc
        lay = Layer(d.width, d.height, "AI / Depth Mask")
        dm = self.canvas.depth_map
        if dm.size() != lay.image.size():
            dm = dm.scaled(lay.image.size(), Qt.AspectRatioMode.IgnoreAspectRatio,
                           Qt.TransformationMode.SmoothTransformation)
        lay.image = dm.convertToFormat(FMT)
        d.layers.insert(d.current + 1, lay)
        d.current += 1
        self.main_win.refresh_layers()
        self.canvas.invalidate()

    def _on_thresh_changed(self, v):
        self.bg_thresh_lbl.setText(str(v))
        self.canvas.depth_bg_threshold = int(v)

    def _on_feather_changed(self, v):
        self.feather_lbl.setText("%d px" % v)
        self.canvas.depth_feather = int(v)


# --------------------------------------------------------------------------
# 5c. Gömülü Chromium AI paneli (Gemini / Copilot / özel adresler)
# --------------------------------------------------------------------------
if HAVE_WEB:
    class _AIPage(QWebEnginePage):
        """target=_blank / pencere açan bağlantıları aynı sayfada açar (giriş akışları için)."""

        def createWindow(self, _type):
            page = QWebEnginePage(self.profile(), self)

            def go(url, me=self, pg=page):
                me.setUrl(url)
                pg.deleteLater()
            page.urlChanged.connect(go)
            return page


class AIPanel(QFrame):
    """iframe benzeri gömülü Chromium: görsel üret, kopyala, tek tıkla tuvale yapıştır."""

    def __init__(self, main, view=None):
        super().__init__()
        self.setObjectName("aipanel")
        self.setStyleSheet("QFrame#aipanel { background: %s; border-left: 1px solid %s; }"
                           % (TH.surface, TH.border))
        self.main = main
        self.view = view
        self._suppress = False
        self._clip_timer = QTimer(self)
        self._clip_timer.setSingleShot(True)
        self._clip_timer.setInterval(180)
        self._clip_timer.timeout.connect(self._auto_paste_now)
        try:
            QApplication.clipboard().dataChanged.connect(self._on_clip_changed)
        except Exception:
            pass

        lay = QVBoxLayout(self)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.setSpacing(6)

        row = QHBoxLayout()
        row.setSpacing(4)
        self.combo = QComboBox()
        self.combo.setMinimumWidth(120)
        self.combo.setToolTip(_("AI service"))
        row.addWidget(self.combo, 1)
        self.btn_back = self._tbtn("back", _("Back"), lambda: self._nav("back"))
        self.btn_fwd = self._tbtn("forward", _("Forward"), lambda: self._nav("forward"))
        self.btn_reload = self._tbtn("reload", _("Reload"), lambda: self._nav("reload"))
        self.btn_ext = self._tbtn("link", _("Open in browser"), self._open_external)
        self.btn_close = self._tbtn("close", _("Close"), main.toggle_ai_panel)
        for b in (self.btn_back, self.btn_fwd, self.btn_reload, self.btn_ext, self.btn_close):
            row.addWidget(b)
        lay.addLayout(row)

        row2 = QHBoxLayout()
        row2.setSpacing(6)
        self.btn_paste = QPushButton(_("Paste into canvas"))
        self.btn_paste.setIcon(ficon("import", 16, TH.accent_text))
        self.btn_paste.setProperty("accent", True)
        self.btn_paste.setToolTip(_("Pastes the image you copied in the browser onto the canvas"))
        self.btn_paste.clicked.connect(self.paste_to_canvas)
        self.btn_send = QPushButton(_("Copy canvas"))
        self.btn_send.setIcon(ficon("copy", 16))
        self.btn_send.setToolTip(_("Copies the whole canvas so you can paste it into the AI chat"))
        self.btn_send.clicked.connect(self.copy_canvas)
        row2.addWidget(self.btn_paste)
        row2.addWidget(self.btn_send)
        row2.addStretch(1)
        lay.addLayout(row2)
        self.auto_cb = QCheckBox(_("Auto-paste images copied here"))
        self.auto_cb.setChecked(bool(main.cfg.get("ai_auto_paste", False)))
        self.auto_cb.toggled.connect(lambda on: main.set_cfg("ai_auto_paste", bool(on), rebuild=False))
        lay.addWidget(self.auto_cb)

        self.holder = QVBoxLayout()
        self.holder.setContentsMargins(0, 0, 0, 0)
        lay.addLayout(self.holder, 1)
        self.msg = QLabel("")
        self.msg.setWordWrap(True)
        self.msg.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.msg.setProperty("role", "hint")
        self.holder.addWidget(self.msg)

        self.reload_services()
        self.combo.currentIndexChanged.connect(lambda i: self.load_service(i))
        if self.view is not None:
            self.holder.addWidget(self.view, 1)
            self.msg.hide()

    def _tbtn(self, icon_name, tip, slot):
        b = QToolButton()
        b.setIcon(ficon(icon_name, 16))
        b.setToolTip(tip)
        b.clicked.connect(lambda checked=False: slot())
        return b

    # ---- servis listesi
    def services(self):
        s = self.main.cfg.get("ai_services") or DEFAULT_AI_SERVICES
        return [x for x in s if x.get("url")]

    def reload_services(self):
        cur = self.combo.currentIndex()
        self.combo.blockSignals(True)
        self.combo.clear()
        for s in self.services():
            self.combo.addItem(s.get("name") or s["url"], s["url"])
        self.combo.setCurrentIndex(max(0, min(cur, self.combo.count() - 1)))
        self.combo.blockSignals(False)

    # ---- web görünümü
    def _make_view(self):
        owner = self.main.web_owner                              # panel yeniden kurulsa da yaşasın
        profile = QWebEngineProfile("PaintLinuxAI", owner)     # kalıcı çerezler: oturum açık kalır
        page = _AIPage(profile, owner)
        view = QWebEngineView(self)
        view.setPage(page)
        st = view.settings()
        for name in ("JavascriptCanAccessClipboard", "JavascriptCanPaste"):
            try:
                st.setAttribute(getattr(QWebEngineSettings.WebAttribute, name), True)
            except Exception:
                pass
        try:                                                    # Qt >= 6.8
            page.permissionRequested.connect(self._on_permission)
        except Exception:
            try:
                page.featurePermissionRequested.connect(self._on_feature_permission)
            except Exception:
                pass
        try:
            profile.downloadRequested.connect(self._on_download)
        except Exception:
            pass
        return view

    def _on_permission(self, perm):
        try:
            name = str(perm.permissionType())
            if "Clipboard" in name:
                perm.grant()
            else:
                perm.deny()
        except Exception:
            pass

    def _on_feature_permission(self, origin, feature):
        try:
            ok = "Clipboard" in str(feature)
            pol = (QWebEnginePage.PermissionPolicy.PermissionGrantedByUser if ok
                   else QWebEnginePage.PermissionPolicy.PermissionDeniedByUser)
            self.view.page().setFeaturePermission(origin, feature, pol)
        except Exception:
            pass

    def _on_download(self, dl):
        """Üretilen görseli 'İndir' ile kaydetmek yerine doğrudan tuvale al."""
        try:
            name = dl.downloadFileName() or "image.png"
            ext = os.path.splitext(name)[1].lower()
            if ext not in (".png", ".jpg", ".jpeg", ".webp", ".bmp", ".gif"):
                dl.cancel()
                return
            dl.setDownloadDirectory(tempfile.gettempdir())
            dl.setDownloadFileName("paint_ai_%d%s" % (random.getrandbits(32), ext))
            dl.isFinishedChanged.connect(lambda d=dl: self._download_done(d))
            dl.accept()
        except Exception:
            pass

    def _download_done(self, dl):
        try:
            if not dl.isFinished():
                return
            path = os.path.join(dl.downloadDirectory(), dl.downloadFileName())
            img = QImage(path)
            if not img.isNull():
                self.main.canvas.paste_image(img)
            try:
                os.remove(path)
            except OSError:
                pass
        except Exception:
            pass

    def ensure_loaded(self):
        if self.view is not None:
            return
        if not HAVE_WEB:
            self.msg.setText(_("QtWebEngine (Chromium) is not installed.") + "\n" +
                             "pip install PySide6-Addons\n\n" +
                             _("Use the 'Open in browser' button meanwhile."))
            return
        self.view = self._make_view()
        self.msg.hide()
        self.holder.addWidget(self.view, 1)
        self.load_service(self.combo.currentIndex())

    def load_service(self, index):
        if self.view is None:
            return
        url = self.combo.itemData(index)
        if url:
            self.view.setUrl(QUrl(url))

    def take_view(self):
        v = self.view
        if v is not None:
            self.holder.removeWidget(v)
            v.setParent(None)
            self.view = None
        return v

    def _nav(self, what):
        if self.view is None:
            return
        {"back": self.view.back, "forward": self.view.forward,
         "reload": self.view.reload}[what]()

    def _open_external(self):
        url = self.combo.currentData()
        if self.view is not None:
            url = self.view.url().toString() or url
        if url:
            QDesktopServices.openUrl(QUrl(url))

    # ---- pano köprüsü
    def paste_to_canvas(self):
        img = self.main.canvas.clipboard_image()
        if img.isNull():
            QToolTip.showText(self.btn_paste.mapToGlobal(QPoint(0, self.btn_paste.height())),
                              _("Clipboard has no image. Use 'Copy image' in the AI page first."),
                              self.btn_paste)
            return
        self.main.canvas.paste_image(img)

    def copy_canvas(self):
        cv = self.main.canvas
        cv.finish_pending()
        cv.commit_text()
        cv.commit_selection()
        img = cv.doc.render().convertToFormat(QImage.Format.Format_ARGB32)
        ba = QByteArray()
        buf = QBuffer(ba)
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        img.save(buf, "PNG")
        buf.close()
        md = QMimeData()
        md.setImageData(img)
        md.setData("image/png", ba)
        md.setData(INTERNAL_CLIP_MIME, QByteArray(b"ai-out"))   # otomatik yapıştırma döngüsünü engelle
        QApplication.clipboard().setMimeData(md)
        QToolTip.showText(self.btn_send.mapToGlobal(QPoint(0, self.btn_send.height())),
                          _("Canvas copied"), self.btn_send)

    def _on_clip_changed(self):
        if not (self.isVisible() and self.auto_cb.isChecked()):
            return
        self._clip_timer.start()

    def _auto_paste_now(self):
        md = QApplication.clipboard().mimeData()
        if md is None or md.hasFormat(INTERNAL_CLIP_MIME):
            return                                    # kendi kopyamız
        if md.hasImage() or md.hasFormat("image/png"):
            img = self.main.canvas.clipboard_image()
            if not img.isNull():
                self.main.canvas.paste_image(img)


# --------------------------------------------------------------------------
# 5d. Ayarlar paneli (yüzen kart)
# --------------------------------------------------------------------------
class SettingsPanel(FloatingPanel):
    def __init__(self, main):
        super().__init__(main.host)
        self.main = main
        cfg = main.cfg
        outer = QVBoxLayout(self)
        outer.setContentsMargins(12, 10, 12, 12)
        outer.setSpacing(8)
        head = QHBoxLayout()
        head.addWidget(_label(_("Settings"), "title"), 1)
        close = QToolButton()
        close.setIcon(ficon("close", 16))
        close.setToolTip(_("Close"))
        close.clicked.connect(main.close_flyout)
        head.addWidget(close)
        outer.addLayout(head)

        sc = QScrollArea()
        sc.setWidgetResizable(True)
        sc.setFrameShape(QFrame.Shape.NoFrame)
        sc.viewport().setAutoFillBackground(False)
        body = QWidget()
        body.setObjectName("flyoutbody")
        lay = QVBoxLayout(body)
        lay.setContentsMargins(0, 0, 6, 0)
        lay.setSpacing(6)
        sc.setWidget(body)
        outer.addWidget(sc, 1)

        def section(icon_name, title):
            row = QHBoxLayout()
            ic = QLabel()
            ic.setPixmap(ficon(icon_name, 18).pixmap(18, 18))
            row.addWidget(ic)
            row.addWidget(_label(title, "title"), 1)
            lay.addSpacing(6)
            lay.addLayout(row)
            card = QFrame()
            card.setObjectName("card")
            f = QFormLayout(card)
            f.setContentsMargins(12, 10, 12, 10)
            f.setHorizontalSpacing(12)
            f.setVerticalSpacing(8)
            f.setFieldGrowthPolicy(QFormLayout.FieldGrowthPolicy.AllNonFixedFieldsGrow)
            lay.addWidget(card)
            return f

        def combo(items, current, key, rebuild=True):
            cb = QComboBox()
            for label, val in items:
                cb.addItem(label, val)
            i = cb.findData(current)
            cb.setCurrentIndex(max(0, i))
            cb.currentIndexChanged.connect(
                lambda _i, c=cb, k=key: main.set_cfg(k, c.currentData(), rebuild=rebuild))
            return cb

        # Görünüm
        f = section("palette", _("Appearance"))
        f.addRow(_("Theme"), combo([(_("Use system setting"), "system"), (_("Light"), "light"),
                                    (_("Dark"), "dark")], cfg["theme"], "theme"))
        f.addRow(_("Accent color"), combo([(_("Blue"), "blue"), (_("Teal"), "teal"),
                                           (_("Green"), "green"), (_("Purple"), "purple"),
                                           (_("Pink"), "pink"), (_("Orange"), "orange")],
                                          cfg["accent"], "accent"))
        fc = QFontComboBox()
        fc.setCurrentFont(QFont(cfg["font"] or QApplication.font().family()))
        fc.currentFontChanged.connect(lambda fnt: main.set_cfg("font", fnt.family()))
        f.addRow(_("Interface font"), fc)
        fs = QSpinBox()
        fs.setRange(8, 18)
        fs.setValue(int(cfg["font_size"]))
        fs.setSuffix(" pt")
        fs.editingFinished.connect(lambda s=fs: main.set_cfg("font_size", int(s.value())))
        f.addRow(_("Font size"), fs)

        # Dil
        f = section("language", _("Language"))
        f.addRow(_("Interface language"),
                 combo([(name, code) for code, name in LANGUAGES], cfg["lang"], "lang"))
        hint = _label(_("Arabic switches the whole layout to right-to-left."), "hint")
        hint.setWordWrap(True)
        f.addRow(hint)

        # Yerleşim
        f = section("layout", _("Layout"))
        f.addRow(_("Ribbon position"), combo([(_("Top"), "top"), (_("Bottom"), "bottom")],
                                             cfg["ribbon_pos"], "ribbon_pos"))
        f.addRow(_("Size panel side"), combo([(_("Left"), "left"), (_("Right"), "right")],
                                             cfg["size_side"], "size_side"))
        f.addRow(_("Layers panel side"), combo([(_("Right"), "right"), (_("Left"), "left")],
                                               cfg["layers_side"], "layers_side"))
        cb1 = QCheckBox(_("Show group labels"))
        cb1.setChecked(bool(cfg["group_labels"]))
        cb1.toggled.connect(lambda on: main.set_cfg("group_labels", bool(on)))
        f.addRow(cb1)
        cb2 = QCheckBox(_("Compact ribbon (smaller icons)"))
        cb2.setChecked(bool(cfg["compact"]))
        cb2.toggled.connect(lambda on: main.set_cfg("compact", bool(on)))
        f.addRow(cb2)

        # AI adresleri
        f = section("robot", _("AI web services"))
        self.ai_list = QListWidget()
        self.ai_list.setMinimumHeight(96)
        self.ai_list.setMaximumHeight(130)
        f.addRow(self.ai_list)
        self.ai_name = QLineEdit()
        self.ai_name.setPlaceholderText(_("Name"))
        self.ai_url = QLineEdit()
        self.ai_url.setPlaceholderText("https://…")
        f.addRow(self.ai_name)
        f.addRow(self.ai_url)
        brow = QHBoxLayout()
        b_add = QPushButton(_("Add"))
        b_add.setProperty("accent", True)
        b_del = QPushButton(_("Remove"))
        b_rst = QPushButton(_("Reset"))
        for b in (b_add, b_del, b_rst):
            brow.addWidget(b)
        f.addRow(brow)
        b_add.clicked.connect(self._ai_add)
        b_del.clicked.connect(self._ai_remove)
        b_rst.clicked.connect(self._ai_reset)
        self._fill_ai()

        # ONNX
        f = section("removebg", _("AI mask (ONNX)"))
        seg = main.canvas.ai_segmenter
        self.onnx_lbl = QLabel(os.path.basename(seg.model_path) if seg.model_path else
                               _("No model loaded"))
        self.onnx_lbl.setProperty("role", "hint")
        b_onnx = QPushButton(_("Open AI mask panel"))
        b_onnx.clicked.connect(main.open_depth_dialog)
        f.addRow(self.onnx_lbl)
        f.addRow(b_onnx)

        lay.addSpacing(8)
        b_reset = QPushButton(_("Reset all settings"))
        b_reset.setIcon(ficon("reset", 16))
        b_reset.clicked.connect(main.reset_cfg)
        lay.addWidget(b_reset)
        lay.addStretch(1)

    def _fill_ai(self):
        self.ai_list.clear()
        for s in self.main.cfg.get("ai_services") or []:
            self.ai_list.addItem("%s  —  %s" % (s.get("name", ""), s.get("url", "")))

    def _commit_ai(self, services):
        self.main.set_cfg("ai_services", services, rebuild=False)
        self._fill_ai()
        if self.main.ai_panel is not None:
            self.main.ai_panel.reload_services()

    def _ai_add(self):
        name, url = self.ai_name.text().strip(), self.ai_url.text().strip()
        if not url:
            return
        if "://" not in url:
            url = "https://" + url
        services = list(self.main.cfg.get("ai_services") or [])
        services.append({"name": name or url, "url": url})
        self.ai_name.clear()
        self.ai_url.clear()
        self._commit_ai(services)

    def _ai_remove(self):
        row = self.ai_list.currentRow()
        services = list(self.main.cfg.get("ai_services") or [])
        if 0 <= row < len(services) and len(services) > 1:
            services.pop(row)
            self._commit_ai(services)

    def _ai_reset(self):
        self._commit_ai([dict(s) for s in DEFAULT_AI_SERVICES])


# --------------------------------------------------------------------------
# 7. Ana pencere
# --------------------------------------------------------------------------
CFG_DEFAULTS = {
    "theme": "system", "accent": "blue", "font": "", "font_size": 10,
    "lang": None, "ribbon_pos": "top", "size_side": "left", "layers_side": "right",
    "group_labels": True, "compact": False, "ai_services": None,
    "ai_auto_paste": False, "size_collapsed": False,
}


class MainWindow(QMainWindow):
    def __init__(self, path=None):
        super().__init__()
        self.settings = QSettings("PaintLinux", "Paint")
        self.cfg = self._load_cfg()
        self.active_slot = 1
        self.custom_colors = []
        self._rebuild_pending = False
        self._flyout = None
        self._flyout_name = None
        self.depth_panel = None
        self.settings_panel = None
        self.ai_panel = None
        self._kept_view = None
        self._status_widgets = []
        self._layers_dirty = True
        self.web_owner = QObject(self)
        self.resize(1180, 780)
        self.setAcceptDrops(True)

        set_language(self.cfg["lang"])
        QApplication.setLayoutDirection(Qt.LayoutDirection.RightToLeft if LANG == "ar"
                                        else Qt.LayoutDirection.LeftToRight)
        apply_app_theme(self.cfg["theme"], self.cfg["accent"], self.cfg["font"],
                        self.cfg["font_size"])

        self.scroll = QScrollArea()
        self.scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.scroll.setWidgetResizable(True)
        self.scroll.setLayoutDirection(Qt.LayoutDirection.LeftToRight)
        self.scroll.viewport().setBackgroundRole(QPalette.ColorRole.Window)
        self.scroll.viewport().setAutoFillBackground(False)
        self.canvas = Canvas(Document(), self.scroll)
        self.canvas.setLayoutDirection(Qt.LayoutDirection.LeftToRight)

        container = QWidget()
        container.setLayoutDirection(Qt.LayoutDirection.LeftToRight)
        cl = QGridLayout(container)
        cl.setContentsMargins(0, 0, 0, 0)
        cl.setRowStretch(0, 1)
        cl.setColumnStretch(0, 1)
        cl.addWidget(self.canvas, 1, 1, Qt.AlignmentFlag.AlignCenter)
        cl.setRowStretch(2, 1)
        cl.setColumnStretch(2, 1)
        self.scroll.setWidget(container)

        self._layers_timer = QTimer(self)
        self._layers_timer.setSingleShot(True)
        self._layers_timer.setInterval(160)
        self._layers_timer.timeout.connect(lambda: self.refresh_layers())

        c = self.canvas
        c.zoomChanged.connect(self._on_zoom)
        c.sizeChanged.connect(self._on_size)
        c.cursorMoved.connect(self._on_cursor)
        c.selectionChanged.connect(self._on_selection)
        c.colorPicked.connect(self._on_picked)
        c.toolRequested.connect(self.set_tool)
        c.edited.connect(self._on_edited)
        c.aaChanged.connect(self._on_aa_changed)
        QApplication.instance().focusChanged.connect(self._on_focus_changed)

        self._restore_state()
        self._build_ui()
        self._sync_ui()
        g = self.settings.value("geometry")
        if g is not None:
            self.restoreGeometry(g)
        if path and os.path.isfile(path):
            self.open_file(path)

    # ------------------------------------------------------------------
    # Ayarlar
    # ------------------------------------------------------------------
    def _load_cfg(self):
        cfg = dict(CFG_DEFAULTS)
        try:
            data = json.loads(self.settings.value("cfg_json", "{}") or "{}")
            if isinstance(data, dict):
                cfg.update({k: v for k, v in data.items() if k in CFG_DEFAULTS})
        except Exception:
            pass
        if cfg["lang"] not in ("tr", "en", "ar"):
            cfg["lang"] = default_language()
        if not cfg.get("ai_services"):
            cfg["ai_services"] = [dict(s) for s in DEFAULT_AI_SERVICES]
        return cfg

    def _save_cfg(self):
        try:
            self.settings.setValue("cfg_json", json.dumps(self.cfg, ensure_ascii=False))
        except Exception:
            pass

    def _restore_state(self):
        try:
            cols = json.loads(self.settings.value("custom_colors", "[]") or "[]")
            self.custom_colors = [QColor(c) for c in cols if QColor(c).isValid()][-10:]
        except Exception:
            self.custom_colors = []
        self.canvas.show_grid = self.settings.value("grid", "false") in (True, "true")

    def set_cfg(self, key, value, rebuild=True):
        self.cfg[key] = value
        self._save_cfg()
        if rebuild:
            self.schedule_rebuild()

    def reset_cfg(self):
        r = QMessageBox.question(self, APP_NAME, _("Reset all settings to their defaults?"))
        if r != QMessageBox.StandardButton.Yes:
            return
        keep_ai = None
        self.cfg = dict(CFG_DEFAULTS)
        self.cfg["lang"] = default_language()
        self.cfg["ai_services"] = [dict(s) for s in DEFAULT_AI_SERVICES]
        del keep_ai
        self._save_cfg()
        self.schedule_rebuild()

    def schedule_rebuild(self):
        if not self._rebuild_pending:
            self._rebuild_pending = True
            QTimer.singleShot(0, self._do_rebuild)

    def _do_rebuild(self):
        if self.depth_panel is not None and self.depth_panel.busy():
            QTimer.singleShot(400, self._do_rebuild)
            return
        self._rebuild_pending = False
        state = {"layers": self.a_layers.isChecked(),
                 "ai": bool(self.ai_panel is not None and self.ai_panel.isVisible()),
                 "flyout": self._flyout_name}
        self.canvas.commit_text()
        set_language(self.cfg["lang"])
        QApplication.setLayoutDirection(Qt.LayoutDirection.RightToLeft if LANG == "ar"
                                        else Qt.LayoutDirection.LeftToRight)
        apply_app_theme(self.cfg["theme"], self.cfg["accent"], self.cfg["font"],
                        self.cfg["font_size"])
        self.canvas.setLayoutDirection(Qt.LayoutDirection.LeftToRight)
        self.scroll.setLayoutDirection(Qt.LayoutDirection.LeftToRight)
        if self.ai_panel is not None:
            self._kept_view = self.ai_panel.take_view()
        self.scroll.setParent(None)
        old = self.takeCentralWidget()
        for a in list(self.actions()):
            self.removeAction(a)
            a.deleteLater()
        sb = self.statusBar()
        for w in self._status_widgets:
            sb.removeWidget(w)
            w.deleteLater()
        self._status_widgets = []
        self.depth_panel = None
        self.settings_panel = None
        self.ai_panel = None
        self._flyout = None
        self._flyout_name = None
        self._build_ui()
        if old is not None:
            old.deleteLater()
        self._sync_ui()
        if state["layers"]:
            self.a_layers.setChecked(True)
            self._toggle_layers()
        if state["ai"]:
            self.toggle_ai_panel()
        if state["flyout"]:
            self.open_flyout(state["flyout"])
        self.update()

    # ------------------------------------------------------------------
    # Arayüz kurulumu
    # ------------------------------------------------------------------
    def _icon_px(self, big=False):
        if self.cfg["compact"]:
            return 24 if big else 16
        return 30 if big else 20

    def _build_ui(self):
        self._build_actions()
        central = QWidget()
        main_layout = QHBoxLayout(central)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)

        self.host = CanvasHost(self.scroll)
        self.host.size_side = self.cfg["size_side"]
        self.host.layers_side = self.cfg["layers_side"]
        self._build_size_panel()
        self._build_layers_dock()

        self.splitter = QSplitter(Qt.Orientation.Horizontal)
        self.splitter.setChildrenCollapsible(False)
        self.splitter.setHandleWidth(1)
        self.splitter.addWidget(self.host)
        self.ai_panel = AIPanel(self, view=self._kept_view)
        self._kept_view = None
        self.splitter.addWidget(self.ai_panel)
        self.splitter.setStretchFactor(0, 1)
        self.splitter.setStretchFactor(1, 0)
        self.ai_panel.hide()

        right = QWidget()
        v = QVBoxLayout(right)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(0)
        self.header = self._build_header()
        self.ribbon = self._build_ribbon()
        self.text_bar = self._build_text_bar()
        v.addWidget(self.header)
        if self.cfg["ribbon_pos"] == "bottom":
            v.addWidget(self.text_bar)
            v.addWidget(self.splitter, 1)
            v.addWidget(self.ribbon)
        else:
            v.addWidget(self.ribbon)
            v.addWidget(self.text_bar)
            v.addWidget(self.splitter, 1)
        main_layout.addWidget(right, 1)
        self.setCentralWidget(central)
        self._build_statusbar()
        self.a_layers.setChecked(False)
        self.dock.hide()

    def _sync_ui(self):
        c = self.canvas
        self.set_tool(c.tool if c.tool in self.tool_acts else "pencil", force=True)
        if c.brush_kind in self.brush_acts:
            self.brush_acts[c.brush_kind].setChecked(True)
        self._sync_shape_buttons()
        self.set_color(1, c.color1)
        self.set_color(2, c.color2)
        for i, sw in enumerate(self.custom_sw):
            sw.set_color(self.custom_colors[i] if i < len(self.custom_colors) else None)
        self._set_size(int(c.size))
        self.opacity_slider.setValue(int(round(c.opacity * 100)))
        self._on_aa_changed(c.anti_aliasing)
        self.a_grid.setChecked(c.show_grid)
        self.outline_cb.setCurrentIndex(max(0, self.outline_cb.findData(
            "b:" + c.shape_outline_brush if c.shape_outline_mode == "brush" else c.shape_outline_mode)))
        self.fill_cb.setCurrentIndex(max(0, self.fill_cb.findData(
            "b:" + c.shape_fill_brush if c.shape_fill_mode == "brush" else c.shape_fill_mode)))
        self._on_zoom(c.zoom)
        self._on_size()
        self._on_selection(c.sel.rect.size() if c.sel else None)
        self._on_edited()
        self.refresh_layers(force=True)
        self.statusBar().setVisible(self.a_status.isChecked())
        self._sync_warp_btn_style(c.warp_enabled)
        self.a_warp.setChecked(c.warp_enabled)

    # ------------------------------------------------------------------
    # Eylemler
    # ------------------------------------------------------------------
    def act(self, text, slot=None, shortcut=None, icon=None, checkable=False):
        a = QAction(text, self)
        if icon is not None:
            a.setIcon(ficon(icon, 20) if isinstance(icon, str) else icon)
        if shortcut:
            if isinstance(shortcut, (list, tuple)):
                a.setShortcuts([QKeySequence(s) for s in shortcut])
            else:
                a.setShortcut(QKeySequence(shortcut))
            a.setToolTip("%s (%s)" % (text, shortcut if isinstance(shortcut, str) else shortcut[0]))
        else:
            a.setToolTip(text)
        a.setCheckable(checkable)
        if slot is not None:
            a.triggered.connect(lambda checked=False, f=slot: f())
        self.addAction(a)
        return a

    def _build_actions(self):
        c = self.canvas
        A = self.act
        self.a_new = A(_("New"), self.new_file, "Ctrl+N", "new")
        self.a_open = A(_("Open…"), lambda: self.open_file(), "Ctrl+O", "open")
        self.a_save = A(_("Save"), self.save, "Ctrl+S", "save")
        self.a_saveas = A(_("Save as…"), self.save_as, "Ctrl+Shift+S", "save")
        self.a_print = A(_("Print…"), self.print_image, "Ctrl+P", "print")
        self.a_props = A(_("Image properties…"), self.show_properties, "Ctrl+E", "info")
        self.a_pastefile = A(_("Paste from file…"), self.paste_from_file, None, "image")
        self.a_exit = A(_("Exit"), self.close, "Ctrl+Q", "exit")
        self.a_undo = A(_("Undo"), c.undo, "Ctrl+Z", "undo")
        self.a_redo = A(_("Redo"), c.redo, ["Ctrl+Y", "Ctrl+Shift+Z"], "redo")
        self.a_cut = A(_("Cut"), c.cut_selection, "Ctrl+X", "cut")
        self.a_copy = A(_("Copy"), c.copy_selection, "Ctrl+C", "copy")
        self.a_paste = A(_("Paste"), self.paste, "Ctrl+V", "paste")
        self.a_selall = A(_("Select all"), c.select_all, "Ctrl+A", "selectall")
        self.a_delete = A(_("Delete"), c.delete_selection, "Delete", "trash")
        self.a_crop = A(_("Crop to selection"), c.crop_to_selection, "Ctrl+Shift+X", "crop")
        self.a_warp = A(_("Perspective Warp"), self._toggle_warp, None, "warp", True)
        self.a_warp.setToolTip(_("Perspective Warp: distorts a selection, shape or text by dragging its 4 corners."))
        self.a_resize = A(_("Resize and skew…"), self.resize_skew, "Ctrl+W", "resize")
        self.a_rot_r = A(_("Rotate right 90°"), lambda: c.rotate(90), None, "rotate_r")
        self.a_rot_l = A(_("Rotate left 90°"), lambda: c.rotate(-90), None, "rotate_l")
        self.a_rot_180 = A(_("Rotate 180°"), lambda: c.rotate(180), None, "rotate_r")
        self.a_flip_v = A(_("Flip vertical"), lambda: c.flip(False), None, "flip_v")
        self.a_flip_h = A(_("Flip horizontal"), lambda: c.flip(True), None, "flip_h")
        self.a_zoom_in = A(_("Zoom in"), lambda: c.zoom_steps(1), ["Ctrl++", "Ctrl+="], "zoom_in")
        self.a_zoom_out = A(_("Zoom out"), lambda: c.zoom_steps(-1), "Ctrl+-", "zoom_out")
        self.a_zoom_100 = A(_("Zoom 100%"), lambda: c.zoom_to(1.0), "Ctrl+0", "search")
        self.a_zoom_fit = A(_("Fit to window"), c.fit_to_window, "Ctrl+9", "fit")
        self.a_grid = A(_("Gridlines"), self._toggle_grid, "Ctrl+G", "grid", True)
        self.a_status = A(_("Status bar"), self._toggle_status, None, None, True)
        self.a_status.setChecked(self.settings.value("status", "true") in (True, "true"))
        self.a_layers = A(_("Layers"), self._toggle_layers, "F7", "layers", True)
        self.a_full = A(_("Full screen"), self._toggle_full, "F11", "fullscreen")
        self.a_settings = A(_("Settings"), lambda: self.open_flyout("settings"), None, "settings", True)
        self.a_ai = A(_("AI image generation"), self.toggle_ai_panel, None, "sparkle", True)
        self.a_ai.setToolTip(_("Opens Gemini / Copilot / your own AI sites inside the app"))

        self.a_smart_select = A(_("Smart object select"), lambda: self.set_tool("smart_select"),
                                None, "wand", True)
        self.a_remove_bg = A(_("Remove background"), self._trigger_remove_bg_from_main, None, "removebg")
        self.a_inpainting = A(_("Delete object & fill"), c.trigger_inpainting_fill, None, "sparkle")
        self.a_expand = A(_("Content-aware expand"),
                          lambda: c.trigger_content_aware_expand(c.doc.width + 100, c.doc.height + 100),
                          None, "expand")
        self.a_depth_map = A(_("AI mask & depth"), self.open_depth_dialog, None, "depth", True)

        self.tool_acts = {}
        self._letter_acts = []

        def tool(key, text, icon, letter=None):
            a = A(text, lambda k=key: self.set_tool(k), None, icon, True)
            if letter:
                a.setToolTip("%s (%s)" % (text, letter))
                la = QAction(self)                 # odak metin alanındayken devre dışı kalan kısayol
                la.setShortcut(QKeySequence(letter))
                la.triggered.connect(lambda checked=False, k=key: self.set_tool(k))
                self.addAction(la)
                self._letter_acts.append(la)
            self.tool_acts[key] = a
            return a

        self.a_select = tool("select", _("Rectangular selection"), "select", "S")
        self.a_free = tool("free", _("Free-form selection"), "free")
        self.a_pencil = tool("pencil", _("Pencil"), "pencil", "P")
        self.a_fill = tool("fill", _("Fill with color"), "fill", "F")
        self.a_text = tool("text", _("Text"), "text", "T")
        self.a_eraser = tool("eraser", _("Eraser"), "eraser", "E")
        self.a_picker = tool("picker", _("Color picker"), "picker", "K")
        self.a_magn = tool("magnifier", _("Magnifier"), "search", "M")
        self.a_brush = tool("brush", _("Brushes"), "brush", "B")
        self.a_shape = tool("shape", _("Shapes"), "shapes", "H")
        self.tool_acts["smart_select"] = self.a_smart_select

    def _on_focus_changed(self, old, new):
        """Tek harfli araç kısayolları, yazı yazılan yerlerde (metin kutusu, AI sayfası) kapanır."""
        typing = isinstance(new, (QLineEdit, QPlainTextEdit, QComboBox)) or \
            (new is not None and hasattr(new, "inherits") and new.inherits("QAbstractSpinBox"))
        try:
            ap = self.ai_panel
            if ap is not None and new is not None and ap.isAncestorOf(new):
                typing = True
            if QWebEngineView is not None and isinstance(new, QWidget):
                w = new
                while w is not None:
                    if isinstance(w, QWebEngineView):
                        typing = True
                        break
                    w = w.parentWidget()
        except Exception:
            pass
        for la in getattr(self, "_letter_acts", []):
            try:
                la.setEnabled(not typing)
            except RuntimeError:
                pass

    # ------------------------------------------------------------------
    # Üst çubuk
    # ------------------------------------------------------------------
    def _menu_button(self, text, menu):
        b = QToolButton()
        b.setText(text)
        b.setProperty("flat_text", True)
        b.setPopupMode(QToolButton.ToolButtonPopupMode.InstantPopup)
        b.setMenu(menu)
        b.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonTextOnly)
        return b

    def _build_header(self):
        w = QWidget()
        w.setObjectName("headerbar")
        w.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        h = QHBoxLayout(w)
        h.setContentsMargins(8, 4, 8, 4)
        h.setSpacing(2)

        fm = QMenu(w)
        for a in (self.a_new, self.a_open, self.a_pastefile):
            fm.addAction(a)
        fm.addSeparator()
        for a in (self.a_save, self.a_saveas):
            fm.addAction(a)
        fm.addSeparator()
        if HAVE_PRINT:
            fm.addAction(self.a_print)
        fm.addAction(self.a_props)
        fm.addSeparator()
        fm.addAction(self.a_exit)

        em = QMenu(w)
        for a in (self.a_undo, self.a_redo):
            em.addAction(a)
        em.addSeparator()
        for a in (self.a_cut, self.a_copy, self.a_paste, self.a_delete):
            em.addAction(a)
        em.addSeparator()
        for a in (self.a_selall, self.a_crop):
            em.addAction(a)

        vm = QMenu(w)
        for a in (self.a_zoom_in, self.a_zoom_out, self.a_zoom_100, self.a_zoom_fit):
            vm.addAction(a)
        vm.addSeparator()
        for a in (self.a_grid, self.a_status, self.a_layers, self.a_full):
            vm.addAction(a)
        vm.addSeparator()
        tm = vm.addMenu(ficon("palette", 18), _("Theme"))
        grp = QActionGroup(tm)
        self.theme_acts = {}
        for key, label in (("system", _("Use system setting")), ("light", _("Light")), ("dark", _("Dark"))):
            a = QAction(label, tm, checkable=True)
            a.setChecked(self.cfg["theme"] == key)
            a.triggered.connect(lambda checked=False, k=key: self.set_cfg("theme", k))
            grp.addAction(a)
            tm.addAction(a)
            self.theme_acts[key] = a

        h.addWidget(self._menu_button(_("File"), fm))
        h.addWidget(self._menu_button(_("Edit"), em))
        h.addWidget(self._menu_button(_("View"), vm))
        h.addSpacing(10)
        for a in (self.a_save, self.a_undo, self.a_redo):
            b = QToolButton()
            b.setDefaultAction(a)
            b.setIconSize(QSize(18, 18))
            b.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonIconOnly)
            h.addWidget(b)
        h.addStretch(1)
        return w

    # ------------------------------------------------------------------
    # Şerit (ribbon) yardımcıları
    # ------------------------------------------------------------------
    def _tb(self, action, big=False, icon_px=None):
        b = QToolButton()
        b.setDefaultAction(action)
        px = icon_px or self._icon_px(big)
        b.setIconSize(QSize(px, px))
        b.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonIconOnly)
        if big:
            b.setMinimumSize(44 if not self.cfg["compact"] else 36, 40 if not self.cfg["compact"] else 32)
        return b

    def _split_button(self, action, menu):
        """Büyük ikon + altında açılır menü oku (WinUI 'split button' görünümü)."""
        w = QWidget()
        v = QVBoxLayout(w)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(0)
        main = self._tb(action, True)
        v.addWidget(main, 0, Qt.AlignmentFlag.AlignHCenter)
        arrow = QToolButton()
        arrow.setIcon(ficon("chev_down", 12))
        arrow.setIconSize(QSize(12, 12))
        arrow.setFixedHeight(14)
        arrow.setMinimumWidth(44 if not self.cfg["compact"] else 36)
        arrow.clicked.connect(lambda checked=False, m=menu, a=arrow: m.popup(
            a.mapToGlobal(QPoint(0, a.height()))))
        v.addWidget(arrow, 0, Qt.AlignmentFlag.AlignHCenter)
        return w

    def _group(self, title, content):
        w = QWidget()
        v = QVBoxLayout(w)
        v.setContentsMargins(8, 6, 8, 2)
        v.setSpacing(2)
        v.addWidget(content, 1, Qt.AlignmentFlag.AlignHCenter)
        if self.cfg["group_labels"]:
            lab = QLabel(title)
            lab.setProperty("role", "group")
            lab.setAlignment(Qt.AlignmentFlag.AlignHCenter)
            v.addWidget(lab)
        return w

    def _set_shape_outline_mode(self, mode):
        self.canvas.shape_outline_mode = mode
        self.canvas.outline = (mode != "none")
        self.canvas.update()

    def _set_shape_fill_mode(self, mode):
        self.canvas.shape_fill_mode = mode
        self.canvas.fill = (mode != "none")
        self.canvas.update()

    def _set_shape_outline(self, key):
        if key.startswith("b:"):
            self.canvas.shape_outline_brush = key[2:]
            self._set_shape_outline_mode("brush")
        else:
            self._set_shape_outline_mode(key)

    def _set_shape_fill(self, key):
        if key.startswith("b:"):
            self.canvas.shape_fill_brush = key[2:]
            self._set_shape_fill_mode("brush")
        else:
            self._set_shape_fill_mode(key)

    def _build_ribbon(self):
        compact = self.cfg["compact"]
        frame = QFrame()
        frame.setObjectName("ribbon")
        frame.setProperty("bottom", self.cfg["ribbon_pos"] == "bottom")
        fl = QVBoxLayout(frame)
        fl.setContentsMargins(0, 0, 0, 0)
        fl.setSpacing(0)
        inner = QWidget()
        row = QHBoxLayout(inner)
        row.setContentsMargins(6, 0, 6, 0)
        row.setSpacing(0)

        # --- Pano
        paste_menu = QMenu(inner)
        paste_menu.addAction(self.a_paste)
        paste_menu.addAction(self.a_pastefile)
        g = QGridLayout()
        g.setSpacing(2)
        g.addWidget(self._split_button(self.a_paste, paste_menu), 0, 0, 2, 1)
        g.addWidget(self._tb(self.a_cut), 0, 1)
        g.addWidget(self._tb(self.a_copy), 1, 1)
        w = QWidget()
        w.setLayout(g)
        row.addWidget(self._group(_("Clipboard"), w))
        row.addWidget(_vsep())

        # --- Görüntü
        sel_menu = QMenu(inner)
        for a in (self.a_select, self.a_free, self.a_smart_select):
            sel_menu.addAction(a)
        sel_menu.addSeparator()
        sel_menu.addAction(self.a_selall)
        sel_menu.addAction(self.a_delete)

        rot_menu = QMenu(inner)
        for a in (self.a_rot_r, self.a_rot_l, self.a_rot_180):
            rot_menu.addAction(a)
        rot_menu.addSeparator()
        rot_menu.addAction(self.a_flip_v)
        rot_menu.addAction(self.a_flip_h)
        rot_menu.addSeparator()
        aw = QWidget()
        ah = QHBoxLayout(aw)
        ah.setContentsMargins(10, 4, 10, 4)
        ah.setSpacing(6)
        ah.addWidget(QLabel(_("Custom angle:")))
        self.angle_sp = QDoubleSpinBox()
        self.angle_sp.setRange(-360.0, 360.0)
        self.angle_sp.setDecimals(1)
        self.angle_sp.setSuffix("°")
        self.angle_sp.setValue(45.0)
        self.angle_sp.setFixedWidth(92)
        self.angle_sp.setToolTip(_("+ is clockwise, − is counter-clockwise.\n"
                                   "Applies to the edited shape, else the selection, else the whole image."))
        ah.addWidget(self.angle_sp)
        ok_btn = QPushButton(_("Apply"))
        ah.addWidget(ok_btn)
        wa = QWidgetAction(rot_menu)
        wa.setDefaultWidget(aw)
        rot_menu.addAction(wa)

        def apply_angle():
            v = self.angle_sp.value()
            rot_menu.close()
            if v:
                self.canvas.rotate(v)
        ok_btn.clicked.connect(apply_angle)
        self.angle_sp.lineEdit().returnPressed.connect(apply_angle)
        rot_btn = QToolButton()
        rot_btn.setIcon(ficon("rotate_r", self._icon_px()))
        rot_btn.setToolTip(_("Rotate / flip"))
        rot_btn.setIconSize(QSize(self._icon_px(), self._icon_px()))
        rot_btn.setPopupMode(QToolButton.ToolButtonPopupMode.InstantPopup)
        rot_btn.setMenu(rot_menu)

        g = QGridLayout()
        g.setSpacing(2)
        g.addWidget(self._split_button(self.a_select, sel_menu), 0, 0, 2, 1)
        g.addWidget(self._tb(self.a_crop), 0, 1)
        g.addWidget(self._tb(self.a_resize), 0, 2)
        g.addWidget(rot_btn, 1, 1)
        g.addWidget(self._tb(self.a_expand), 1, 2)
        w = QWidget()
        w.setLayout(g)
        row.addWidget(self._group(_("Image"), w))
        row.addWidget(_vsep())

        # --- AI araçları
        g = QGridLayout()
        g.setSpacing(2)
        g.addWidget(self._tb(self.a_remove_bg), 0, 0)
        g.addWidget(self._tb(self.a_inpainting), 0, 1)
        g.addWidget(self._tb(self.a_depth_map), 1, 0)
        g.addWidget(self._tb(self.a_smart_select), 1, 1)
        w = QWidget()
        w.setLayout(g)
        row.addWidget(self._group(_("AI tools"), w))
        row.addWidget(_vsep())

        # --- Araçlar
        g = QGridLayout()
        g.setSpacing(2)
        for i, a in enumerate((self.a_pencil, self.a_fill, self.a_text,
                               self.a_eraser, self.a_picker, self.a_magn)):
            g.addWidget(self._tb(a), i // 3, i % 3)
        w = QWidget()
        w.setLayout(g)
        row.addWidget(self._group(_("Tools"), w))
        row.addWidget(_vsep())

        # --- Fırçalar
        bm = QMenu(inner)
        grp = QActionGroup(bm)
        self.brush_acts = {}
        for key, label in BRUSHES:
            a = QAction(brush_icon(key, 20), _(label), bm, checkable=True)
            a.triggered.connect(lambda checked=False, k=key: self.set_brush(k))
            grp.addAction(a)
            bm.addAction(a)
            self.brush_acts[key] = a
        self.brush_acts[self.canvas.brush_kind].setChecked(True)
        row.addWidget(self._group(_("Brushes"), self._split_button(self.a_brush, bm)))
        row.addWidget(_vsep())

        # --- Şekiller
        self.shape_btns = {}
        sgrid = QGridLayout()
        sgrid.setSpacing(1)
        sgrid.setContentsMargins(0, 0, 0, 0)
        sw_, sh_ = (24, 20) if compact else (28, 22)
        for i, (key, label) in enumerate(SHAPES):
            b = QToolButton()
            b.setIcon(shape_icon(key, 24))
            b.setIconSize(QSize(16, 16))
            b.setToolTip(_(label))
            b.setCheckable(True)
            b.setFixedSize(sw_, sh_)
            b.clicked.connect(lambda checked=False, k=key: self.set_shape(k))
            sgrid.addWidget(b, i % 3, i // 3)
            self.shape_btns[key] = b
        sw = QWidget()
        sw.setLayout(sgrid)
        row.addWidget(self._group(_("Shapes"), sw))

        def style_combo(tip, setter):
            cb = QComboBox()
            cb.setToolTip(tip)
            cb.setIconSize(QSize(18, 18))
            cb.addItem(_("None"), "none")
            cb.addItem(_("Solid"), "solid")
            for k, lbl in BRUSHES:
                cb.addItem(brush_icon(k, 18), _(lbl), "b:" + k)
            cb.setMinimumWidth(130)
            cb.currentIndexChanged.connect(lambda i, c=cb: setter(c.itemData(i)))
            return cb

        self.outline_cb = style_combo(_("Outline (primary color): none / solid / custom brush"),
                                      self._set_shape_outline)
        self.fill_cb = style_combo(_("Fill (secondary color): none / solid / custom brush"),
                                   self._set_shape_fill)
        stg = QGridLayout()
        stg.setContentsMargins(0, 0, 0, 0)
        stg.setHorizontalSpacing(6)
        stg.setVerticalSpacing(4)
        stg.addWidget(QLabel(_("Outline")), 0, 0)
        stg.addWidget(self.outline_cb, 0, 1)
        stg.addWidget(QLabel(_("Fill")), 1, 0)
        stg.addWidget(self.fill_cb, 1, 1)
        stw = QWidget()
        stw.setLayout(stg)
        row.addWidget(self._group(_("Shape style"), stw))
        row.addWidget(_vsep())

        # --- Kenar yumuşatma
        self.aa_btn = QToolButton()
        self.aa_btn.setText("AA")
        self.aa_btn.setCheckable(True)
        self.aa_btn.setToolTip(self.a_aa_tip())
        self.aa_btn.setMinimumSize(44, 36)
        self.aa_btn.toggled.connect(lambda on: self.canvas.set_anti_aliasing(on))
        row.addWidget(self._group(_("Edges"), self.aa_btn))
        row.addWidget(_vsep())

        # --- Boyut menüsü
        szm = QMenu(inner)
        for s in SIZES:
            a = szm.addAction(line_icon(s), "%d px" % s)
            a.triggered.connect(lambda checked=False, v=s: self._set_size(v))
        szb = QToolButton()
        szb.setIcon(ficon("size", self._icon_px(True)))
        szb.setIconSize(QSize(self._icon_px(True), self._icon_px(True)))
        szb.setToolTip(_("Size"))
        szb.setMenu(szm)
        szb.setPopupMode(QToolButton.ToolButtonPopupMode.InstantPopup)
        szb.setMinimumSize(44, 40)
        self.size_btn = szb
        row.addWidget(self._group(_("Size"), szb))
        row.addWidget(_vsep())

        # --- Renkler
        cw = QWidget()
        g = QGridLayout(cw)
        g.setContentsMargins(0, 0, 0, 0)
        g.setSpacing(0)
        self.sw1 = Swatch("black", 24)
        self.sw1.setToolTip(_("Primary color (line / foreground)"))
        self.sw2 = Swatch("white", 24)
        self.sw2.setToolTip(_("Secondary color (fill / background)"))
        self.sw1.pressed.connect(lambda b: self._select_slot(1))
        self.sw2.pressed.connect(lambda b: self._select_slot(2))
        g.addWidget(self.sw1, 0, 0, Qt.AlignmentFlag.AlignCenter)
        g.addWidget(self.sw2, 1, 0, Qt.AlignmentFlag.AlignCenter)
        self.custom_sw = []
        for r, cols in enumerate((PALETTE_1, PALETTE_2, [None] * 10)):
            for i, col in enumerate(cols):
                s = Swatch(col, 14)
                s.pressed.connect(lambda b, sw=s: self._palette_click(sw, b))
                if col is None:
                    self.custom_sw.append(s)
                g.addWidget(s, r, i + 1)
        wheel = QToolButton()
        wheel.setIcon(color_wheel_icon(24))
        wheel.setToolTip(_("Edit colors"))
        wheel.setIconSize(QSize(26, 26))
        wheel.clicked.connect(self._edit_color)
        g.addWidget(wheel, 0, 11, 2, 1)
        row.addWidget(self._group(_("Colors"), cw))

        # --- AI (Renkler ile Warp arasının tam ortası)
        row.addStretch(1)
        ai_btn = self._tb(self.a_ai, True)
        row.addWidget(self._group(_("AI"), ai_btn))
        row.addStretch(1)

        # --- Warp / Katmanlar / Ayarlar
        self.warp_btn = self._tb(self.a_warp, True)
        row.addWidget(self._group(_("Warp"), self.warp_btn))
        row.addWidget(_vsep())
        row.addWidget(self._group(_("Layers"), self._tb(self.a_layers, True)))
        row.addWidget(self._group(_("Settings"), self._tb(self.a_settings, True)))

        sc = RibbonScroll()
        sc.setWidgetResizable(True)
        sc.setFrameShape(QFrame.Shape.NoFrame)
        sc.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        sc.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        sc.setWidget(inner)
        sc.viewport().setAutoFillBackground(False)
        sc.setFixedHeight(inner.sizeHint().height() + 12)
        fl.addWidget(sc)
        return frame

    def a_aa_tip(self):
        return _("Anti-Aliasing: when off, edges are not smoothed (Fill tool stays crisp).\n"
                 "New shapes and texts keep the AA state they were added with.")

    def _build_text_bar(self):
        bar = QFrame()
        bar.setObjectName("textbar")
        h = QHBoxLayout(bar)
        h.setContentsMargins(10, 4, 10, 4)
        h.setSpacing(6)
        self.font_cb = QFontComboBox()
        self.font_cb.setMaximumWidth(240)
        self.size_sp = QSpinBox()
        self.size_sp.setRange(4, 800)
        self.size_sp.setValue(int(self.canvas.tf["size"]))
        self.size_sp.setSuffix(" px")
        h.addWidget(self.font_cb)
        h.addWidget(self.size_sp)
        self.fmt_btns = {}
        for key, label, style in (("bold", "B", "font-weight:bold;"),
                                  ("italic", "I", "font-style:italic;"),
                                  ("underline", "U", "text-decoration:underline;"),
                                  ("strike", "S", "text-decoration:line-through;")):
            b = QToolButton()
            b.setText(label)
            b.setCheckable(True)
            b.setChecked(bool(self.canvas.tf[key]))
            b.setMinimumSize(30, 28)
            b.setStyleSheet("QToolButton { %s }" % style)
            b.toggled.connect(lambda on, k=key: self.canvas.set_text_options(**{k: on}))
            h.addWidget(b)
            self.fmt_btns[key] = b
        self.opaque_cb = QCheckBox(_("Opaque background"))
        self.opaque_cb.setChecked(bool(self.canvas.tf["opaque"]))
        self.opaque_cb.toggled.connect(lambda on: self.canvas.set_text_options(opaque=on))
        h.addWidget(self.opaque_cb)
        h.addStretch(1)
        fam = self.canvas.tf.get("family")
        if fam:
            self.font_cb.setCurrentFont(QFont(fam))
        self.font_cb.currentFontChanged.connect(
            lambda f: self.canvas.set_text_options(family=f.family()))
        self.size_sp.valueChanged.connect(lambda v: self.canvas.set_text_options(size=v))
        self.canvas.tf["family"] = self.font_cb.currentFont().family()
        bar.hide()
        return bar

    # ------------------------------------------------------------------
    # Durum çubuğu
    # ------------------------------------------------------------------
    def _build_statusbar(self):
        sb = self.statusBar()
        sb.setSizeGripEnabled(False)
        self.lbl_cursor = QLabel("")
        self.lbl_sel = QLabel("")
        self.lbl_size = QLabel("")
        for l in (self.lbl_cursor, self.lbl_sel, self.lbl_size):
            l.setMinimumWidth(96)
        self.lbl_zoom = QLabel("100%")
        self.lbl_zoom.setMinimumWidth(48)
        self.lbl_zoom.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.slider = QSlider(Qt.Orientation.Horizontal)
        self.slider.setRange(0, 1000)
        self.slider.setFixedWidth(150)
        self.slider.setValue(self._zoom_to_slider(self.canvas.zoom))
        self.slider.valueChanged.connect(lambda v: self.canvas.zoom_to(self._slider_to_zoom(v)))

        def mk_icon(name, tip, slot):
            b = QToolButton()
            b.setIcon(ficon(name, 16))
            b.setIconSize(QSize(16, 16))
            b.setToolTip(tip)
            b.clicked.connect(lambda checked=False: slot())
            return b

        left = []
        for icon_name, lbl, tip in (("search", self.lbl_cursor, _("Cursor position")),
                                    ("select", self.lbl_sel, _("Selection size")),
                                    ("image", self.lbl_size, _("Canvas size"))):
            ic = QLabel()
            ic.setPixmap(ficon(icon_name, 14, TH.subtext).pixmap(14, 14))
            ic.setToolTip(tip)
            lbl.setToolTip(tip)
            sb.addWidget(ic)
            sb.addWidget(lbl)
            left += [ic, lbl]
        zout = mk_icon("zoom_out", _("Zoom out"), self.a_zoom_out.trigger)
        zin = mk_icon("zoom_in", _("Zoom in"), self.a_zoom_in.trigger)
        fit = mk_icon("fit", _("Fit to window") + " (Ctrl+9)", self.a_zoom_fit.trigger)
        perm = [self.lbl_zoom, zout, self.slider, zin, fit]
        for w in perm:
            sb.addPermanentWidget(w)
        self._status_widgets = left + perm

    @staticmethod
    def _slider_to_zoom(v):
        return 0.125 * (128 ** (v / 1000.0))

    @staticmethod
    def _zoom_to_slider(z):
        return int(round(math.log(max(z, 0.125) / 0.125) / math.log(128) * 1000))

    # ------------------------------------------------------------------
    # Boyut / opaklık paneli (alt alta, WinUI kaydırıcıları)
    # ------------------------------------------------------------------
    def _build_size_panel(self):
        p = FloatingPanel(self.host)
        p.collapsed = bool(self.cfg.get("size_collapsed"))
        v = QVBoxLayout(p)
        v.setContentsMargins(12, 8, 12, 12)
        v.setSpacing(6)
        head = QHBoxLayout()
        head.setSpacing(6)
        self.panel_title = _label(_("Brush"), "title")
        head.addWidget(self.panel_title, 1)
        self.panel_toggle = QToolButton()
        self.panel_toggle.setFixedSize(26, 26)
        self.panel_toggle.clicked.connect(self._toggle_size_panel)
        head.addWidget(self.panel_toggle)
        v.addLayout(head)

        self.size_content = QWidget()
        sc = QVBoxLayout(self.size_content)
        sc.setContentsMargins(0, 0, 0, 0)
        sc.setSpacing(4)

        def block(icon_name, title, slider, value_lbl):
            top = QHBoxLayout()
            top.setSpacing(6)
            ic = QLabel()
            ic.setPixmap(ficon(icon_name, 16).pixmap(16, 16))
            top.addWidget(ic)
            top.addWidget(QLabel(title), 1)
            value_lbl.setProperty("role", "hint")
            top.addWidget(value_lbl)
            sc.addLayout(top)
            sc.addWidget(slider)
            sc.addSpacing(6)

        self.size_slider = QSlider(Qt.Orientation.Horizontal)
        self.size_slider.setRange(1, 64)
        self.size_label = QLabel("3 px")
        self.opacity_slider = QSlider(Qt.Orientation.Horizontal)
        self.opacity_slider.setRange(0, 100)
        self.opacity_label = QLabel("100%")
        block("size", _("Size"), self.size_slider, self.size_label)
        block("opacity", _("Opacity"), self.opacity_slider, self.opacity_label)
        v.addWidget(self.size_content)
        self.host.size_panel = p
        self.size_panel = p
        self._apply_size_collapsed()

        self.size_slider.setValue(int(self.canvas.size))
        self.opacity_slider.setValue(int(round(self.canvas.opacity * 100)))
        self.size_slider.valueChanged.connect(self._set_size_from_slider)
        self.opacity_slider.valueChanged.connect(self._set_opacity_from_slider)
        self._set_size_from_slider(self.size_slider.value())
        self._set_opacity_from_slider(self.opacity_slider.value())

    def _apply_size_collapsed(self):
        p = self.size_panel
        col = p.collapsed
        self.size_content.setVisible(not col)
        self.panel_title.setVisible(not col)
        self.panel_toggle.setIcon(ficon("size" if col else "chev_down", 16))
        self.panel_toggle.setToolTip(_("Show size / opacity sliders") if col
                                     else _("Collapse size / opacity sliders"))
        p.set_transparent(False)
        p.layout().activate()
        p.adjustSize()

    def _toggle_size_panel(self):
        p = self.size_panel
        p.collapsed = not p.collapsed
        self.cfg["size_collapsed"] = p.collapsed
        self._save_cfg()
        self._apply_size_collapsed()
        self.host.relayout()

    def _set_size_from_slider(self, v):
        self.canvas.size = v
        self.size_label.setText("%d px" % v)
        if hasattr(self, "size_btn") and self.size_btn:
            self.size_btn.setToolTip(_("Size") + ": %d px" % v)
        self.canvas.refresh_shape_style()

    def _set_opacity_from_slider(self, v):
        self.canvas.opacity = v / 100.0
        self.opacity_label.setText("%d%%" % v)

    def _set_size(self, v):
        self.canvas.size = v
        if hasattr(self, "size_slider") and self.size_slider:
            self.size_slider.blockSignals(True)
            self.size_slider.setValue(v)
            self.size_slider.blockSignals(False)
            self.size_label.setText("%d px" % v)
        if hasattr(self, "size_btn") and self.size_btn:
            self.size_btn.setToolTip(_("Size") + ": %d px" % v)
        self.canvas.refresh_shape_style()

    # ------------------------------------------------------------------
    # Katmanlar paneli
    # ------------------------------------------------------------------
    def _build_layers_dock(self):
        self.dock = FloatingPanel(self.host)
        v = QVBoxLayout(self.dock)
        v.setContentsMargins(10, 8, 10, 10)
        v.setSpacing(6)
        head = QHBoxLayout()
        head.addWidget(_label(_("Layers"), "title"), 1)
        close = QToolButton()
        close.setIcon(ficon("close", 16))
        close.setToolTip(_("Close"))
        close.clicked.connect(lambda checked=False: (
            self.a_layers.setChecked(False), self._toggle_layers()))
        head.addWidget(close)
        v.addLayout(head)
        self.layer_list = QListWidget()
        self.layer_list.setIconSize(QSize(56, 38))
        self.layer_list.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        v.addWidget(self.layer_list, 1)
        row = QHBoxLayout()
        row.setSpacing(2)
        for icon_name, tip, slot in (("plus", _("New layer"), self.layer_add),
                                     ("copy", _("Duplicate layer"), self.layer_dup),
                                     ("arrow_up", _("Move up"), lambda: self.layer_move(1)),
                                     ("arrow_down", _("Move down"), lambda: self.layer_move(-1)),
                                     ("merge", _("Merge down"), self.layer_merge),
                                     ("trash", _("Delete layer"), self.layer_delete)):
            b = QToolButton()
            b.setIcon(ficon(icon_name, 18))
            b.setIconSize(QSize(18, 18))
            b.setToolTip(tip)
            b.clicked.connect(lambda checked=False, f=slot: f())
            row.addWidget(b)
        v.addLayout(row)
        orow = QHBoxLayout()
        orow.addWidget(QLabel(_("Opacity")), 1)
        self.layer_op_lbl = QLabel("100%")
        self.layer_op_lbl.setProperty("role", "hint")
        orow.addWidget(self.layer_op_lbl)
        v.addLayout(orow)
        self.op_slider = QSlider(Qt.Orientation.Horizontal)
        self.op_slider.setRange(0, 100)
        self.op_slider.setValue(100)
        v.addWidget(self.op_slider)
        self.host.layers_panel = self.dock
        self.layer_list.currentRowChanged.connect(self._layer_selected)
        self.layer_list.itemChanged.connect(self._layer_item_changed)
        self.op_slider.valueChanged.connect(self._layer_opacity)

    @staticmethod
    def _layer_thumbnail(qimg, w=56, h=38):
        pm = QPixmap(w, h)
        pm.fill(QColor("#ffffff"))
        tp = QPainter(pm)
        tp.fillRect(0, 0, w // 2, h // 2, QColor("#dcdcdc"))
        tp.fillRect(w // 2, h // 2, w - w // 2, h - h // 2, QColor("#dcdcdc"))
        if not qimg.isNull():
            scaled = qimg.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatio,
                                 Qt.TransformationMode.FastTransformation
                                 if qimg.width() * qimg.height() > 4_000_000
                                 else Qt.TransformationMode.SmoothTransformation)
            tp.drawImage((w - scaled.width()) // 2, (h - scaled.height()) // 2, scaled)
        tp.end()
        return QIcon(pm)

    def refresh_layers(self, force=False):
        if not hasattr(self, "dock"):
            return
        if not force and not self.dock.isVisible():
            self._layers_dirty = True
            return
        self._layers_dirty = False
        d = self.canvas.doc
        self.layer_list.blockSignals(True)
        self.op_slider.blockSignals(True)
        self.layer_list.clear()
        for i in reversed(range(len(d.layers))):
            l = d.layers[i]
            it = QListWidgetItem(self._layer_thumbnail(l.image), l.name)
            it.setFlags(Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsSelectable |
                        Qt.ItemFlag.ItemIsUserCheckable | Qt.ItemFlag.ItemIsEditable)
            it.setCheckState(Qt.CheckState.Checked if l.visible else Qt.CheckState.Unchecked)
            it.setData(Qt.ItemDataRole.UserRole, i)
            self.layer_list.addItem(it)
            if i == d.current:
                self.layer_list.setCurrentItem(it)
        v = int(d.layers[d.current].opacity * 100)
        self.op_slider.setValue(v)
        self.layer_op_lbl.setText("%d%%" % v)
        self.layer_list.blockSignals(False)
        self.op_slider.blockSignals(False)

    def _layer_selected(self, row):
        if row < 0:
            return
        idx = self.layer_list.item(row).data(Qt.ItemDataRole.UserRole)
        d = self.canvas.doc
        if idx != d.current:
            self.canvas.finish_pending()
            self.canvas.commit_selection()
            d.current = idx
            self.op_slider.blockSignals(True)
            self.op_slider.setValue(int(d.layers[idx].opacity * 100))
            self.layer_op_lbl.setText("%d%%" % self.op_slider.value())
            self.op_slider.blockSignals(False)

    def _layer_item_changed(self, it):
        idx = it.data(Qt.ItemDataRole.UserRole)
        l = self.canvas.doc.layers[idx]
        l.name = it.text()
        l.visible = it.checkState() == Qt.CheckState.Checked
        self.canvas.invalidate()

    def _layer_opacity(self, v):
        self.canvas.doc.layers[self.canvas.doc.current].opacity = v / 100.0
        self.layer_op_lbl.setText("%d%%" % v)
        self.canvas.invalidate()

    def _prep_layer_edit(self):
        self.canvas.finish_pending()
        self.canvas.commit_text()
        self.canvas.commit_selection()
        self.canvas.begin_edit()

    def layer_add(self):
        self._prep_layer_edit()
        d = self.canvas.doc
        d.layers.insert(d.current + 1, Layer(d.width, d.height, "Layer %d" % (len(d.layers) + 1)))
        d.current += 1
        self.refresh_layers()
        self.canvas.invalidate()

    def layer_dup(self):
        self._prep_layer_edit()
        d = self.canvas.doc
        c = d.layers[d.current].clone()
        c.name += " copy"
        d.layers.insert(d.current + 1, c)
        d.current += 1
        self.refresh_layers()
        self.canvas.invalidate()

    def layer_delete(self):
        d = self.canvas.doc
        if len(d.layers) <= 1:
            return
        self._prep_layer_edit()
        del d.layers[d.current]
        d.current = max(0, d.current - 1)
        self.refresh_layers()
        self.canvas.invalidate()

    def layer_move(self, direction):
        d = self.canvas.doc
        j = d.current + direction
        if not (0 <= j < len(d.layers)):
            return
        self._prep_layer_edit()
        d.layers[d.current], d.layers[j] = d.layers[j], d.layers[d.current]
        d.current = j
        self.refresh_layers()
        self.canvas.invalidate()

    def layer_merge(self):
        d = self.canvas.doc
        if d.current == 0:
            return
        self._prep_layer_edit()
        top = d.layers[d.current]
        below = d.layers[d.current - 1]
        p = QPainter(below.image)
        p.setOpacity(top.opacity if top.visible else 0.0)
        p.drawImage(0, 0, top.image)
        p.end()
        del d.layers[d.current]
        d.current -= 1
        self.refresh_layers()
        self.canvas.invalidate()

    # ------------------------------------------------------------------
    # Yüzen paneller (ayarlar / AI maske) ve AI web paneli
    # ------------------------------------------------------------------
    def open_flyout(self, name):
        if self._flyout_name == name:
            self.close_flyout()
            return
        self.close_flyout()
        if name == "settings":
            self.settings_panel = SettingsPanel(self)
            panel = self.settings_panel
        else:
            if self.depth_panel is None:
                self.depth_panel = DepthMapPanel(self)
            elif self.canvas.depth_map is not None:
                self.depth_panel._refresh_preview(self.canvas.depth_map)
            panel = self.depth_panel
        self._flyout, self._flyout_name = panel, name
        self.host.flyout = panel
        panel.show()
        self.host.relayout()
        self.a_settings.setChecked(name == "settings")
        self.a_depth_map.setChecked(name == "depth")

    def close_flyout(self):
        p = self._flyout
        name = self._flyout_name
        self._flyout = None
        self._flyout_name = None
        self.host.flyout = None
        if p is not None:
            p.hide()
            if name == "settings":
                p.deleteLater()
                self.settings_panel = None
        if hasattr(self, "a_settings"):
            self.a_settings.setChecked(False)
            self.a_depth_map.setChecked(False)

    def open_depth_dialog(self):
        self.open_flyout("depth")

    def _trigger_remove_bg_from_main(self):
        if self._flyout_name != "depth":
            self.open_flyout("depth")
        if self.depth_panel is not None:
            self.depth_panel._remove_bg_now()

    def toggle_ai_panel(self):
        if self.ai_panel is None:
            return
        show = not self.ai_panel.isVisible()
        self.ai_panel.setVisible(show)
        self.a_ai.setChecked(show)
        if show:
            self.ai_panel.ensure_loaded()
            tot = max(600, self.splitter.width())
            self.splitter.setSizes([max(320, tot - 470), 470])
        self.host.relayout()

    # ------------------------------------------------------------------
    # Araç / renk durumu
    # ------------------------------------------------------------------
    def set_tool(self, tool, force=False):
        if force:
            self.canvas.tool = None
        self.canvas.set_tool(tool)
        t = self.canvas.tool
        for key, a in self.tool_acts.items():
            on = (key == t)
            if key == "select":
                on = t == "select"
            a.setChecked(on)
        self.text_bar.setVisible(t == "text")
        self._sync_shape_buttons()

    def _sync_shape_buttons(self):
        """Şekil galerisindeki seçili göstergesi yalnızca Şekil aracı etkinken görünür."""
        active = self.canvas.tool == "shape"
        for key, b in self.shape_btns.items():
            b.blockSignals(True)
            b.setChecked(active and key == self.canvas.shape_kind)
            b.blockSignals(False)

    def set_brush(self, kind):
        self.canvas.brush_kind = kind
        self.brush_acts[kind].setChecked(True)
        if self.canvas.tool != "shape":
            self.set_tool("brush")
        else:
            self.canvas.update()

    def set_shape(self, kind):
        self.canvas.finish_pending()
        self.canvas.shape_kind = kind
        self.set_tool("shape")
        self._sync_shape_buttons()

    def set_color(self, slot, color):
        color = QColor(color)
        if slot == 1:
            self.canvas.color1 = color
            self.sw1.set_color(color)
        else:
            self.canvas.color2 = color
            self.sw2.set_color(color)
        self.sw1.set_active(self.active_slot == 1)
        self.sw2.set_active(self.active_slot == 2)
        self.canvas.refresh_shape_style()          # şekil + yazı (anında)

    def _select_slot(self, slot):
        self.active_slot = slot
        self.sw1.set_active(slot == 1)
        self.sw2.set_active(slot == 2)

    def _refocus_text(self):
        ed = self.canvas.text_edit
        if ed is not None:
            ed.setFocus()

    def _palette_click(self, sw, button):
        if sw.color is None:
            self._edit_color()
            return
        slot = 2 if button == Qt.MouseButton.RightButton else self.active_slot
        self.set_color(slot, sw.color)
        self._refocus_text()

    def _edit_color(self):
        cur = self.canvas.color1 if self.active_slot == 1 else self.canvas.color2
        c = QColorDialog.getColor(cur, self, _("Edit colors"),
                                  QColorDialog.ColorDialogOption.ShowAlphaChannel)
        if not c.isValid():
            self._refocus_text()
            return
        self.set_color(self.active_slot, c)
        self.custom_colors.append(c)
        self.custom_colors = self.custom_colors[-10:]
        for i, sw in enumerate(self.custom_sw):
            sw.set_color(self.custom_colors[i] if i < len(self.custom_colors) else None)
        self.settings.setValue("custom_colors", json.dumps([x.name(QColor.NameFormat.HexArgb)
                                                            for x in self.custom_colors]))
        self._refocus_text()

    def _on_picked(self, color, right):
        self.set_color(2 if right else 1, color)

    # ------------------------------------------------------------------
    # Durum bildirimleri
    # ------------------------------------------------------------------
    def _on_zoom(self, z):
        self.lbl_zoom.setText("%g%%" % round(z * 100, 1))
        self.slider.blockSignals(True)
        self.slider.setValue(self._zoom_to_slider(z))
        self.slider.blockSignals(False)

    def _on_size(self):
        d = self.canvas.doc
        drag = self.canvas.drag
        if drag and drag.get("type") == "canvas" and drag.get("size"):
            w, h = drag["size"]
        else:
            w, h = d.width, d.height
        self.lbl_size.setText("%d × %dpx" % (w, h))

    def _on_cursor(self, x, y):
        self.lbl_cursor.setText("%d, %dpx" % (x, y) if x >= 0 else "")

    def _on_selection(self, size):
        has = size is not None
        self.lbl_sel.setText("%d × %dpx" % (size.width(), size.height()) if has else "")
        stable = self.canvas.has_selection()
        for a in (self.a_cut, self.a_copy, self.a_delete, self.a_crop):
            a.setEnabled(stable)

    def _on_edited(self):
        d = self.canvas.doc
        self.a_undo.setEnabled(bool(d.undo_stack))
        self.a_redo.setEnabled(bool(d.redo_stack))
        title = d.title if d.path else _("Untitled")
        self.setWindowTitle("%s%s - %s" % ("*" if d.dirty else "", title, APP_NAME))
        self._layers_timer.start()
        self._on_selection(self.canvas.sel.rect.size() if self.canvas.sel else None)

    def _on_aa_changed(self, enabled):
        if hasattr(self, "aa_btn") and self.aa_btn:
            self.aa_btn.blockSignals(True)
            self.aa_btn.setChecked(bool(enabled))
            self.aa_btn.blockSignals(False)

    def _toggle_warp(self):
        on = self.a_warp.isChecked()
        self.canvas.set_warp_enabled(on)
        self._sync_warp_btn_style(on)

    def _sync_warp_btn_style(self, on):
        if hasattr(self, "warp_btn") and self.warp_btn:
            self.warp_btn.setStyleSheet(
                "QToolButton { background-color: #16a34a; border-radius: 6px; }"
                "QToolButton:hover { background-color: #15803d; }" if on else "")

    # ------------------------------------------------------------------
    # Pano / dosya işlemleri
    # ------------------------------------------------------------------
    def paste(self):
        img = self.canvas.clipboard_image()
        if img.isNull():
            return
        self.canvas.paste_image(img)

    def paste_from_file(self):
        path, _f = QFileDialog.getOpenFileName(self, _("Paste from file…").rstrip("…"), "",
                                               self._open_filter())
        if path:
            img = QImage(path)
            if img.isNull():
                QMessageBox.warning(self, APP_NAME, _("Could not open this image."))
                return
            self.canvas.paste_image(img)

    def resize_skew(self):
        c = self.canvas
        if c.sel is not None:
            w, h = c.sel.rect.width(), c.sel.rect.height()
        else:
            w, h = c.doc.width, c.doc.height
        dlg = ResizeDialog(w, h, c.sel is not None, self)
        if dlg.exec():
            nw, nh, kh, kv = dlg.result_values()
            c.apply_resize(nw, nh, kh, kv)

    def show_properties(self):
        dlg = PropertiesDialog(self.canvas.doc, self)
        if dlg.exec():
            self.canvas.finish_pending()
            self.canvas.commit_selection()
            if (dlg.w.value(), dlg.h.value()) != (self.canvas.doc.width, self.canvas.doc.height):
                self.canvas.begin_edit()
                self.canvas.resize_canvas(dlg.w.value(), dlg.h.value())
                self.refresh_layers()

    @staticmethod
    def _open_filter():
        return (_("Paint Layer File") + " (*.paint);;" +
                _("Images") + " (*.png *.jpg *.jpeg *.bmp *.gif *.tif *.tiff *.webp *.ico);;" +
                _("All files") + " (*)")

    @staticmethod
    def _save_filters():
        avail = {bytes(b).decode().lower() for b in QImageWriter.supportedImageFormats()}
        out = [(_("Paint Layer File") + " (*.paint)", "paint")]
        spec = [("PNG", "png", "*.png"), ("JPEG", "jpg", "*.jpg *.jpeg"),
                ("BMP", "bmp", "*.bmp"), ("TIFF", "tiff", "*.tif *.tiff"),
                ("WebP", "webp", "*.webp")]
        for n, ext, p in spec:
            if ext in avail or (ext == "jpg" and "jpeg" in avail) or (ext == "tiff" and "tif" in avail):
                out.append(("%s (%s)" % (n, p), ext))
        return out

    def confirm_discard(self):
        d = self.canvas.doc
        if not d.dirty:
            return True
        r = QMessageBox.question(
            self, APP_NAME, _("Do you want to save changes to %s?") % (d.title if d.path else _("Untitled")),
            QMessageBox.StandardButton.Save | QMessageBox.StandardButton.Discard |
            QMessageBox.StandardButton.Cancel)
        if r == QMessageBox.StandardButton.Save:
            return self.save()
        return r == QMessageBox.StandardButton.Discard

    def new_file(self):
        if not self.confirm_discard():
            return
        self.canvas.set_document(Document())
        self.refresh_layers()

    def open_file(self, path=None):
        if not self.confirm_discard():
            return
        if not path:
            path, _f = QFileDialog.getOpenFileName(self, _("Open…").rstrip("…"), "", self._open_filter())
        if not path:
            return
        if path.lower().endswith(".paint"):
            try:
                doc = self._read_paint_package(path)
            except Exception as exc:
                QMessageBox.warning(self, APP_NAME, _("The file could not be opened.") +
                                    "\n%s\n%s" % (os.path.basename(path), exc))
                return
            self.canvas.set_document(doc)
            self.refresh_layers()
            return
        img = QImage(path)
        if img.isNull():
            QMessageBox.warning(self, APP_NAME, _("Could not open this image."))
            return
        doc = Document(image=img)
        doc.path = path
        self.canvas.set_document(doc)
        self.refresh_layers()

    def _write_paint_package(self, path, doc):
        manifest = {"format": "paintlinux-layers-v1", "width": doc.width, "height": doc.height,
                    "current": doc.current, "layers": []}
        with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for idx, lay in enumerate(doc.layers):
                entry = "layers/layer_%03d.png" % idx
                buf = QBuffer()
                buf.open(QIODevice.OpenModeFlag.WriteOnly)
                lay.image.save(buf, "PNG")
                zf.writestr(entry, bytes(buf.data()))
                manifest["layers"].append({"name": lay.name, "visible": bool(lay.visible),
                                           "opacity": float(lay.opacity), "file": entry})
            zf.writestr("manifest.json", json.dumps(manifest, ensure_ascii=False).encode("utf-8"))
        return True

    def _read_paint_package(self, path):
        if not zipfile.is_zipfile(path):
            raise ValueError(_("Not a valid layered .paint archive."))
        with zipfile.ZipFile(path, "r") as zf:
            names = set(zf.namelist())
            if "manifest.json" not in names:
                raise ValueError("manifest.json")
            data = json.loads(zf.read("manifest.json").decode("utf-8"))
            layers_meta = data.get("layers") or []
            if not layers_meta:
                raise ValueError(_("Layer data is empty."))
            loaded = []
            for item in layers_meta:
                fname = item.get("file")
                if not fname or fname not in names:
                    raise ValueError("%s: %s" % (_("Missing layer file"), fname))
                img = QImage.fromData(zf.read(fname), "PNG")
                if img.isNull():
                    raise ValueError("%s: %s" % (_("Could not read layer image"), fname))
                lay = Layer(img.width(), img.height(), item.get("name", "Layer"))
                lay.image = img.convertToFormat(FMT)
                lay.visible = bool(item.get("visible", True))
                lay.opacity = float(item.get("opacity", 1.0))
                loaded.append(lay)
            doc = Document(w=loaded[0].image.width(), h=loaded[0].image.height())
            doc.layers = loaded
            doc.current = max(0, min(int(data.get("current", 0)), len(loaded) - 1))
            doc.path = path
            doc.dirty = False
            return doc

    def save(self):
        d = self.canvas.doc
        if d.path:
            return self._write(d.path)
        return self.save_as()

    def save_as(self):
        d = self.canvas.doc
        filters = self._save_filters()
        start = d.path or os.path.join(os.path.expanduser("~"), (d.title if d.path else _("Untitled")) + ".png")
        path, chosen = QFileDialog.getSaveFileName(self, _("Save as…").rstrip("…"), start,
                                                   ";;".join(f for f, _x in filters))
        if not path:
            return False
        if not os.path.splitext(path)[1]:
            path += "." + dict(filters).get(chosen, "png")
        if self._write(path):
            d.path = path
            self._on_edited()
            return True
        return False

    def _write(self, path):
        c = self.canvas
        c.finish_pending()
        c.commit_text()
        c.commit_selection()
        img = c.doc.render()
        ext = os.path.splitext(path)[1].lower().lstrip(".")
        if ext == "paint":
            try:
                ok = self._write_paint_package(path, c.doc)
            except Exception as exc:
                QMessageBox.warning(self, APP_NAME, _("Could not save the file:") + "\n%s\n%s" % (path, exc))
                return False
            if ok:
                c.doc.dirty = False
                self._on_edited()
            return ok
        if ext in ("jpg", "jpeg", "bmp"):
            flat = QImage(img.size(), QImage.Format.Format_RGB32)
            flat.fill(QColor("white"))
            p = QPainter(flat)
            p.drawImage(0, 0, img)
            p.end()
            img = flat
        ok = img.save(path, None, 95) if ext in ("jpg", "jpeg", "webp") else img.save(path)
        if not ok:
            QMessageBox.warning(self, APP_NAME, _("Could not save the file:") + "\n%s" % path)
            return False
        c.doc.dirty = False
        self._on_edited()
        return True

    def print_image(self):
        if not HAVE_PRINT:
            return
        self.canvas.commit_selection()
        printer = QPrinter()
        if QPrintDialog(printer, self).exec():
            img = self.canvas.doc.render()
            p = QPainter(printer)
            r = p.viewport()
            sz = img.size().scaled(r.size(), Qt.AspectRatioMode.KeepAspectRatio)
            p.setViewport(r.x(), r.y(), sz.width(), sz.height())
            p.setWindow(img.rect())
            p.drawImage(0, 0, img)
            p.end()

    # ------------------------------------------------------------------
    # Görünüm
    # ------------------------------------------------------------------
    def _toggle_grid(self):
        self.canvas.show_grid = self.a_grid.isChecked()
        self.settings.setValue("grid", self.canvas.show_grid)
        self.canvas.update()

    def _toggle_status(self):
        self.statusBar().setVisible(self.a_status.isChecked())
        self.settings.setValue("status", self.a_status.isChecked())

    def _toggle_layers(self):
        on = self.a_layers.isChecked()
        self.dock.setVisible(on)
        if on:
            self.refresh_layers(force=True)
        self.host.relayout()

    def _toggle_full(self):
        self.showNormal() if self.isFullScreen() else self.showFullScreen()

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()

    def dropEvent(self, e):
        urls = e.mimeData().urls()
        if urls and urls[0].isLocalFile():
            self.open_file(urls[0].toLocalFile())

    def closeEvent(self, e):
        if self.depth_panel is not None and self.depth_panel.busy():
            QMessageBox.information(self, APP_NAME, _("An AI job is still running. Please wait for it to finish."))
            e.ignore()
            return
        self.canvas.finish_pending()
        self.canvas.commit_text()
        self.canvas.commit_selection()
        if self.confirm_discard():
            self.settings.setValue("geometry", self.saveGeometry())
            self.settings.setValue("grid", self.canvas.show_grid)
            e.accept()
        else:
            e.ignore()


def main():
    QGuiApplication.setDesktopFileName("org.paintlinux.Paint")
    try:
        QApplication.setAttribute(Qt.ApplicationAttribute.AA_ShareOpenGLContexts)
    except Exception:
        pass
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setOrganizationName("PaintLinux")
    win = MainWindow(sys.argv[1] if len(sys.argv) > 1 else None)
    logo_path = os.path.join(_BASE_DIR, "logo.png")
    if os.path.isfile(logo_path):
        win.setWindowIcon(QIcon(logo_path))
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
